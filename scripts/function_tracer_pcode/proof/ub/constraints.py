# -*- coding: utf-8 -*-
"""
C言語の未定義動作（UB）を除外するSMT制約を生成するモジュール

現在サポートされているUB:
1. 符号付き整数の -MIN_INT オーバーフロー (bvneg on INT_MIN)
2. シフト量がビット幅以上になるシフト演算
3. signed left shift の表現不能オーバーフロー（guarded subset）

将来拡張予定:
- INT_MIN / -1 オーバーフロー
- signed left shift の表現不能オーバーフロー
- ポインタ演算のUB
"""

from dataclasses import dataclass
from typing import Callable, Set, List, Optional, TYPE_CHECKING, Tuple

from scripts.function_tracer_pcode.core import (
    FunctionReturnAnalysis,
    Expression,
    ExpressionType,
    Condition,
)
from scripts.function_tracer_pcode.analysis.debug import summarize_expression

# 型チェック用のインポート（循環参照を避けるため）
if TYPE_CHECKING:
    from scripts.function_tracer_pcode.proof.formula.builder import ParameterInfo


#: The constraint kinds this builder can emit, in emission order (Issue #344 E5:
#: the M2 record names exactly these; a kind outside this tuple is never emitted).
UB_CONSTRAINT_KINDS: Tuple[str, ...] = (
    "negate_min",
    "shift_count",
    "signed_left_shift_overflow",
)

#: The version of the builder's rules.  Change it whenever a kind is added or the
#: forms a kind recognizes change (the M2 record and the research premise manifest
#: carry it).
UB_CONSTRAINT_BUILDER_VERSION = "ub-constraint-builder-v1"


@dataclass(frozen=True)
class UbConstraintEntry:
    """One emitted UB constraint: its kind, the comment line and the assertion line."""

    kind: str
    comment: str
    assertion: str

    def __post_init__(self) -> None:
        if self.kind not in UB_CONSTRAINT_KINDS:
            raise ValueError(f"unknown UB constraint kind: {self.kind}")


class UbConstraintBuilder:
    """未定義動作（UB）を除外するSMT制約を生成するクラス"""
    
    def __init__(self, debug: bool = False):
        self.debug = debug
    
    def _debug_print(self, msg: str):
        if self.debug:
            print(f"[UbConstraintBuilder] {msg}")
    
    def build_constraints(
        self,
        analysis: FunctionReturnAnalysis,
        param_infos: List['ParameterInfo'],
        constraint_types: Optional[Set[str]] = None,
        symbol_replace_fn: Optional[Callable[[str], str]] = None,
    ) -> List[str]:
        """
        UB除外制約を生成
        
        Args:
            analysis: 関数解析結果
            param_infos: パラメータ情報（SMT名・ビット幅付き）
            constraint_types: 生成する制約タイプのセット
                None の場合は全タイプを生成
                例: {"negate_min", "shift_count", "signed_left_shift_overflow"}
            symbol_replace_fn: Expression.to_smt() で得た元名を
                SMT変数名へ置換する関数
        
        Returns:
            SMT-LIB形式の制約行のリスト
        """
        return [
            line
            for entry in self.build_constraint_entries(
                analysis,
                param_infos,
                constraint_types=constraint_types,
                symbol_replace_fn=symbol_replace_fn,
            )
            for line in (entry.comment, entry.assertion)
        ]

    def build_constraint_entries(
        self,
        analysis: FunctionReturnAnalysis,
        param_infos: List['ParameterInfo'],
        constraint_types: Optional[Set[str]] = None,
        symbol_replace_fn: Optional[Callable[[str], str]] = None,
    ) -> List["UbConstraintEntry"]:
        """UB除外制約を、種類つきの記録として生成する（Issue #344 E5 の M2 の記録）。

        ``build_constraints`` はこの記録の行を並べたもの（出力は従来と同じ）。
        種類の順序は ``UB_CONSTRAINT_KINDS`` の順。各 ``_build_*`` は
        「comment 行・assert 行」の組を順に返す（組の構造はここで検査する）。
        """
        if constraint_types is None:
            constraint_types = set(UB_CONSTRAINT_KINDS)
        builders = {
            "negate_min": lambda: self._build_negate_min_constraints(
                analysis, param_infos, symbol_replace_fn=symbol_replace_fn,
            ),
            "shift_count": lambda: self._build_shift_count_constraints(
                analysis, symbol_replace_fn=symbol_replace_fn,
            ),
            "signed_left_shift_overflow": lambda: self._build_signed_left_shift_constraints(
                analysis, symbol_replace_fn=symbol_replace_fn,
            ),
        }
        entries: List[UbConstraintEntry] = []
        for kind in UB_CONSTRAINT_KINDS:
            if kind not in constraint_types:
                continue
            lines = builders[kind]()
            if len(lines) % 2:
                raise ValueError(f"UB constraint builder {kind} emitted an unpaired line")
            for comment, assertion in zip(lines[0::2], lines[1::2]):
                if not comment.startswith(";") or not assertion.startswith("(assert "):
                    raise ValueError(f"UB constraint builder {kind} emitted a malformed pair")
                entries.append(UbConstraintEntry(kind, comment, assertion))
        return entries

    def _build_shift_count_constraints(
        self,
        analysis: FunctionReturnAnalysis,
        symbol_replace_fn: Optional[Callable[[str], str]] = None,
    ) -> List[str]:
        """
        シフト量がビット幅未満であることを要求する制約を生成

        Cでは左右シフトともに、shift count が負または
        左オペランドのビット幅以上だと未定義動作。
        BV上では負値も大きな unsigned 値として表現されるため、
        `bvult rhs width` を課すことで両方を除外できる。
        """
        shift_sites = self._collect_shift_sites(analysis)
        if not shift_sites:
            self._debug_print("No shift operations found for UB constraints")
            return []

        constraints: List[str] = []
        seen: Set[Tuple[str, int, int, str]] = set()

        for operator, shift_expr in shift_sites:
            if len(shift_expr.operands) < 2:
                continue

            left = shift_expr.operands[0]
            right = shift_expr.operands[1]
            left_bits = left.get_bit_width()
            right_bits = right.get_bit_width()

            if left_bits <= 0 or right_bits <= 0:
                continue

            if self._is_shift_count_statically_safe(right, left_bits):
                continue

            right_smt = right.to_smt()
            if symbol_replace_fn is not None:
                try:
                    right_smt = symbol_replace_fn(right)
                except TypeError:
                    right_smt = symbol_replace_fn(right_smt)

            key = (right_smt, left_bits, right_bits, operator)
            if key in seen:
                continue
            seen.add(key)

            comment = (
                f"; Exclude UB: {operator} shift amount must be < {left_bits} bits"
            )
            constraint = (
                f"(assert (bvult {right_smt} (_ bv{left_bits} {right_bits})))"
            )
            constraints.append(comment)
            constraints.append(constraint)

            self._debug_print(
                f"Added shift-count UB constraint for {operator}: {right_smt} < {left_bits}"
            )

        return constraints

    def _build_signed_left_shift_constraints(
        self,
        analysis: FunctionReturnAnalysis,
        symbol_replace_fn: Optional[Callable[[str], str]] = None,
    ) -> List[str]:
        """
        signed left shift overflow を guarded に除外する制約を生成

        対象は次の保守的 subset のみ:
        - INT_LEFT(lhs, rhs)
        - lhs が正の定数
        - shift 結果が signed 演算文脈で使われている

        これにより unsigned left shift まで誤って制約しないようにする。
        """
        signed_shift_sites = self._collect_signed_left_shift_sites(analysis)
        if not signed_shift_sites:
            self._debug_print("No guarded signed-left-shift sites found")
            return []

        constraints: List[str] = []
        seen: Set[Tuple[str, int, int]] = set()

        for shift_expr in signed_shift_sites:
            if len(shift_expr.operands) < 2:
                continue

            left = shift_expr.operands[0]
            right = shift_expr.operands[1]
            bound = self._get_signed_left_shift_safe_bound(left, shift_expr.get_bit_width())
            if bound is None:
                continue

            if self._is_shift_count_statically_safe(right, bound):
                continue

            right_smt = right.to_smt()
            if symbol_replace_fn is not None:
                try:
                    right_smt = symbol_replace_fn(right)
                except TypeError:
                    right_smt = symbol_replace_fn(right_smt)

            right_bits = right.get_bit_width()
            key = (right_smt, right_bits, bound)
            if key in seen:
                continue
            seen.add(key)

            comment = (
                "; Exclude UB: signed left shift overflow requires "
                f"shift < {bound}"
            )
            constraint = (
                f"(assert (bvult {right_smt} (_ bv{bound} {right_bits})))"
            )
            constraints.append(comment)
            constraints.append(constraint)
            self._debug_print(
                f"Added signed-left-shift UB constraint: {right_smt} < {bound}"
            )

        return constraints
    
    def _build_negate_min_constraints(
        self,
        analysis: FunctionReturnAnalysis,
        param_infos: List['ParameterInfo'],
        symbol_replace_fn: Optional[Callable[[str], str]] = None,
    ) -> List[str]:
        """
        -INT_MIN オーバーフローを除外する制約を生成

        検出対象:
        - 戻り値式・ケース条件式の中の INT_2COMP (bvneg)
        - オペランドがパラメータなら、そのパラメータが signed のとき
        - オペランドが任意の式なら、signed 演算文脈（INT_SLESS 等）の下にあるとき
          （unsigned の負号は C で定義済みなので除外しない）

        生成制約:
        - (assert (not (= <operand> (_ bvINT_MIN WIDTH))))
        """
        negation_sites = self._collect_negation_sites(analysis)
        if not negation_sites:
            self._debug_print("No negation sites found")
            return []

        constraints: List[str] = []
        seen: Set[Tuple[str, int]] = set()

        for site, signed_context in negation_sites:
            operand = site.operands[0] if getattr(site, "operands", None) else None
            if operand is None or operand.expr_type == ExpressionType.CONSTANT:
                continue

            if operand.expr_type == ExpressionType.PARAMETER:
                param_info = self._find_param_info(getattr(operand, "name", None), param_infos)
                if param_info is None:
                    self._debug_print(
                        f"Warning: Parameter '{getattr(operand, 'name', None)}' not found in param_infos"
                    )
                    continue
                if not getattr(param_info, "is_signed", True):
                    self._debug_print(
                        f"Skipping unsigned negation of {param_info.smt_name} (defined behaviour)"
                    )
                    continue
                operand_smt = param_info.smt_name
                width = int(param_info.bit_width)
            else:
                if not signed_context:
                    if self.debug:
                        self._debug_print(
                            "Skipping negation outside signed context: "
                            f"{summarize_expression(operand)}"
                        )
                    continue
                width = int(operand.get_bit_width() or 0)
                if width <= 0:
                    continue
                operand_smt = operand.to_smt()
                if symbol_replace_fn is not None:
                    try:
                        operand_smt = symbol_replace_fn(operand)
                    except TypeError:
                        operand_smt = symbol_replace_fn(operand_smt)

            key = (operand_smt, width)
            if key in seen:
                continue
            seen.add(key)

            min_val = 2 ** (width - 1)
            comment = (
                f"; Exclude UB: -({operand_smt}) when {operand_smt} = INT{width}_MIN"
            )
            constraint = (
                f"(assert (not (= {operand_smt} (_ bv{min_val} {width}))))"
            )
            constraints.append(comment)
            constraints.append(constraint)
            self._debug_print(
                f"Added constraint: {operand_smt} != {min_val} ({width}bit MIN)"
            )

        return constraints

    def _collect_negation_sites(
        self,
        analysis: FunctionReturnAnalysis,
    ) -> List[Tuple[Expression, bool]]:
        """戻り値式とケース条件式から INT_2COMP サイトを (式, signed文脈) で収集"""
        sites: List[Tuple[Expression, bool]] = []
        for ret in analysis.returns:
            self._walk_expression_for_negation(ret.value, sites, signed_context=False)
            for cond in ret.conditions:
                self._walk_expression_for_negation(
                    getattr(cond, "expression", None),
                    sites,
                    signed_context=False,
                )
        return sites

    def _walk_expression_for_negation(
        self,
        expr: Optional[Expression],
        sites: List[Tuple[Expression, bool]],
        signed_context: bool,
    ) -> None:
        if expr is None:
            return
        next_signed_context = signed_context or self._is_signed_operation(expr)
        if (
            getattr(expr, "expr_type", None) == ExpressionType.UNARY_OP
            and getattr(expr, "operator", None) == "INT_2COMP"
        ):
            sites.append((expr, next_signed_context))
        if hasattr(expr, "operands") and expr.operands:
            for operand in expr.operands:
                if operand is not None:
                    self._walk_expression_for_negation(operand, sites, next_signed_context)

    def _collect_shift_sites(
        self,
        analysis: FunctionReturnAnalysis
    ) -> List[Tuple[str, Expression]]:
        """Expression中のシフト演算を収集"""
        shift_sites: List[Tuple[str, Expression]] = []

        for ret in analysis.returns:
            self._walk_expression_for_shift(ret.value, shift_sites)
            for cond in ret.conditions:
                self._walk_expression_for_shift(cond.expression, shift_sites)

        return shift_sites

    def _collect_signed_left_shift_sites(
        self,
        analysis: FunctionReturnAnalysis
    ) -> List[Expression]:
        """signed 演算文脈で使われる INT_LEFT を収集"""
        shift_sites: List[Expression] = []
        for ret in analysis.returns:
            self._walk_expression_for_signed_left_shift(ret.value, shift_sites, signed_context=False)
            for cond in ret.conditions:
                self._walk_expression_for_signed_left_shift(
                    cond.expression,
                    shift_sites,
                    signed_context=False,
                )
        return shift_sites

    def _walk_expression_for_shift(
        self,
        expr: Optional[Expression],
        shift_sites: List[Tuple[str, Expression]]
    ) -> None:
        """Expressionツリーを再帰走査してシフト演算を収集"""
        if expr is None:
            return

        if (
            expr.expr_type == ExpressionType.BINARY_OP
            and expr.operator in {"INT_LEFT", "INT_RIGHT", "INT_SRIGHT"}
        ):
            shift_sites.append((expr.operator, expr))

        if hasattr(expr, "operands") and expr.operands:
            for operand in expr.operands:
                self._walk_expression_for_shift(operand, shift_sites)

    def _walk_expression_for_signed_left_shift(
        self,
        expr: Optional[Expression],
        shift_sites: List[Expression],
        signed_context: bool
    ) -> None:
        """signed 文脈を伝播しながら INT_LEFT を収集"""
        if expr is None:
            return

        next_signed_context = signed_context or self._is_signed_operation(expr)

        if (
            expr.expr_type == ExpressionType.BINARY_OP
            and expr.operator == "INT_LEFT"
            and next_signed_context
        ):
            shift_sites.append(expr)

        if hasattr(expr, "operands") and expr.operands:
            for operand in expr.operands:
                self._walk_expression_for_signed_left_shift(
                    operand,
                    shift_sites,
                    signed_context=next_signed_context,
                )

    def _is_shift_count_statically_safe(
        self,
        expr: Expression,
        width_bits: int
    ) -> bool:
        """定数シフト量が自明に安全かチェック"""
        if expr.expr_type != ExpressionType.CONSTANT:
            return False

        return 0 <= expr.value < width_bits

    def _get_signed_left_shift_safe_bound(
        self,
        left: Expression,
        result_bits: int
    ) -> Optional[int]:
        """正の定数 lhs に対して overflow しない shift 上限（排他的）を返す"""
        if left.expr_type != ExpressionType.CONSTANT:
            return None

        value = left.value
        if not isinstance(value, int) or value <= 0:
            return None

        if result_bits <= 1:
            return None

        signed_max = (1 << (result_bits - 1)) - 1
        if value > signed_max:
            return None

        bound = result_bits - value.bit_length()
        if bound <= 0:
            return None

        return bound

    def _is_signed_operation(self, expr: Expression) -> bool:
        """式ノードが signed 演算文脈を作るか"""
        if expr.expr_type != ExpressionType.BINARY_OP:
            return False

        return expr.operator in {
            "INT_SDIV",
            "INT_SREM",
            "INT_SLESS",
            "INT_SLESSEQUAL",
            "INT_SRIGHT",
        }
    
    def _find_param_info(
        self,
        param_name: str,
        param_infos: List['ParameterInfo']
    ) -> Optional['ParameterInfo']:
        """
        パラメータ名からParameterInfoを検索
        
        Args:
            param_name: 元のパラメータ名（"param_1" など）
            param_infos: ParameterInfoのリスト
        
        Returns:
            見つかったParameterInfo、見つからなければNone
        """
        for info in param_infos:
            if info.original_name == param_name:
                return info
        return None
