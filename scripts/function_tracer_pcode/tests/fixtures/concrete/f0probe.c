/* Built for the f0probe_* fixtures (#331) as PIE executables, one per
 * ``<cc> -O<n> f0probe.c -o f0probe-<arch>-<cc>-O<n>`` with
 *   arm64:  aarch64-linux-gnu-gcc (11.4) | clang --target=aarch64-linux-gnu (14)
 *   mips64: mips64-linux-gnuabi64-gcc (10.3) | clang --target=mips64-linux-gnuabi64 -mabi=64 (14)
 * (the container's toolchains); the fixtures name a binary ``synthetic:f0probe-...``
 * and identify it by its SHA-256 (tests/tools/record_concrete_fixture.py
 * --from-fixture --synthetic-root re-records them). */
/* F0 (#331) probe: input-derived addresses, stack lifetime, callee-saved
 * entry values, UB kinds and compile-time UB exploitation.  Every function
 * takes scalar arguments only (the concrete input surface is registers).
 * NI = never inline, so each function has its own entry. */
#include <stddef.h>
#define NI __attribute__((noinline))

int g_data[8] = {1, 2, 3, 4, 5, 6, 7, 8};
int g_neighbour[8] = {101, 102, 103, 104, 105, 106, 107, 108};
static const int c_table[8] = {11, 13, 17, 19, 23, 29, 31, 37};
static const int c_after[4] = {41, 43, 47, 53};
volatile int g_sink;

/* ---------------- A: addresses ---------------- */
NI int a1_deref_int(long p) { return *(const int *)p; }
NI long a1_deref_long(long p) { return *(const long *)p; }
NI int a2_store_reload(long p, int v) { *(int *)p = v; return *(int *)p + 1; }
NI int a2_alias_int_float(long p, long q) { *(int *)p = 1; *(float *)q = 2.0f; return *(int *)p; }
NI int a2_alias_int_int(long p, long q) { *(int *)p = 1; *(int *)q = 2; return *(int *)p; }
NI int a3_const_index(int x) { return c_table[x]; }
NI int a3_const_masked(int x) { return c_table[x & 7]; }
NI int a3_const_minus1(int x) { return c_table[x - 1]; }
NI int a3_data_index(int x) { return g_data[x]; }
NI int a3_data_store(int x, int v) { g_data[x] = v; return g_data[x & 7]; }
NI int a4_local_index(int x, int y) { int a[8]; for (int i = 0; i < 8; i++) a[i] = y + i; return a[x]; }
NI int a4_local_masked(int x, int y) { int a[8]; for (int i = 0; i < 8; i++) a[i] = y + i; return a[x & 7]; }
NI int a4_loop_bound(int n, int y) {
    volatile int a[8]; int s = 0;
    for (int i = 0; i < 8; i++) a[i] = y + i;
    for (int i = 0; i < n; i++) s += a[i];
    return s;
}
NI int a5_switch(int x) {
    switch (x) {
    case 0: return 3; case 1: return 7; case 2: return 12; case 3: return 18;
    case 4: return 25; case 5: return 33; case 6: return 42; case 7: return 52;
    case 8: return 63; case 9: return 75; default: return -1;
    }
}
NI static int f_add(int v) { return v + 1; }
NI static int f_mul(int v) { return v * 3; }
NI static int f_neg(int v) { return -v; }
NI static int f_sq(int v) { return v * v; }
static int (*const fn_table[4])(int) = {f_add, f_mul, f_neg, f_sq};
NI int a6_fn_table(int x, int v) { return fn_table[x & 3](v); }
NI int a6_fn_table_unmasked(int x, int v) { return fn_table[x](v); }
NI int a6_fn_param(long f, int v) { return ((int (*)(int))f)(v); }
NI int a7_vla(int n, int y) {
    volatile int a[n];
    for (int i = 0; i < n; i++) a[i] = y + i;
    return a[n - 1];
}
NI int a7_vla_first(int n, int y) { volatile int a[n]; a[0] = y; return a[0] + n; }
NI int a8_copy_loop(int n, int y) {
    volatile char s[16], d[16];
    for (int i = 0; i < 16; i++) s[i] = (char)(y + i);
    for (int i = 0; i < n; i++) d[i] = s[i];
    return d[0] + d[n > 0 ? n - 1 : 0];
}
NI static int *a9_helper(int y) { volatile int local = y; return (int *)&local; }
NI int a9_dangling(int y) { int *p = a9_helper(y); return *p; }
NI int a10_write_literal(int x) { char *s = (char *)"hello"; s[x & 3] = 'X'; return s[0]; }
NI int a10_write_const(int x, int v) { int *p = (int *)&c_after[0]; p[x & 3] = v; return c_after[0]; }
NI int a11_smash(int x, int v) {
    volatile int a[4];
    a[x] = v;
    return a[0];
}
NI long a12_image_value(long x) { return x * 3 + 1; }
NI int a12_compare_value(long x) { return x > 0x100000 ? 1 : 2; }

/* ---------------- N: normal paths ---------------- */
NI static int n_leaf(int v) { return v ^ 0x55; }
NI int n1_nonleaf(int x, int y) {
    int a = x * 7, b = y * 5;
    int c = n_leaf(a);
    int d = n_leaf(b);
    return a + b + c + d;
}
NI int n1_many_live(int x) {
    int a = x + 1, b = x + 2, c = x + 3, d = x + 4, e = x + 5, f = x + 6;
    int r = n_leaf(a);
    r += n_leaf(b) + n_leaf(c);
    return r + a + b + c + d + e + f;
}
NI int n3_tail(int x) { return n_leaf(x + 3); }
NI static int n6_fill(int *p, int n, int v) { for (int i = 0; i < n; i++) p[i] = v + i; return n; }
NI int n6_pass_local(int y) { int a[4]; n6_fill(a, 4, y); return a[0] + a[3]; }
NI static int n7_rec(int n) { return n <= 0 ? 0 : n + n7_rec(n - 1); }
NI int n7_recursion(int n) { return n7_rec(n & 15); }
NI static long n8_nine(long a, long b, long c, long d, long e, long f, long g, long h, long i, long j) {
    return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i + 10 * j;
}
NI long n8_stack_args(long x) { return n8_nine(x, x + 1, x + 2, x + 3, x + 4, x + 5, x + 6, x + 7, x + 8, x + 9); }
#include <stdarg.h>
NI static int n9_sum(int n, ...) {
    va_list ap; va_start(ap, n); int s = 0;
    for (int i = 0; i < n; i++) s += va_arg(ap, int);
    va_end(ap); return s;
}
NI int n9_varargs(int x) { return n9_sum(3, x, x + 1, x + 2); }
NI int n10_walk(int y) {
    int buf[8]; int *p, *end = buf + 8; int s = 0, i = 0;
    for (p = buf; p != end; ++p) *p = y + i++;
    for (p = buf; p < end; ++p) s += *p;
    return s;
}
NI int n10_const_loop_after_branch(int x, int y) {
    volatile int a[8];
    if (x > 0) y += 2;
    for (int i = 0; i < 8; i++) a[i] = y + i;
    int s = 0;
    for (int i = 0; i < 8; i++) s += a[i];
    return s;
}

/* ---------------- B: UB kinds ---------------- */
NI int b1_neg_lshift(int x) { return x << 2; }
NI long b1_neg_lshift_long(long x) { return x << 3; }
NI int b2_shift_var(int x, int n) { return x << n; }
NI int b2_shift_var_right(int x, int n) { return x >> n; }
NI int b3_div(int x, int y) { return x / y; }
NI int b3_add(int x, int y) { return x + y; }
NI int b4_fp_to_int(double d) { return (int)d; }
NI int b5_uninit_callee_saved(int c, int x) {
    int y;
    if (c) y = x * 3;
    n_leaf(x);
    return y + 1;
}
NI int b5_uninit_stack(int c) { volatile int y; if (c) y = 5; return y; }
NI unsigned b7_hash(unsigned h, unsigned c) { return (h << 5) + h + c; }
NI unsigned b7_ushift(unsigned x) { return x << 4; }

/* ---------------- C: compile-time UB exploitation ---------------- */
NI int c1_plus_one(int x) { return x + 1 > x; }
NI int c1_check(int x) { if (x + 100 < x) return -1; return x / 2; }
NI int c2_trip(int x) { int n = 0; for (int i = x; i <= x + 3; i++) n++; return n; }
NI int c3_fold(int x) { return (x * 2) / 2; }
NI int c4_uninit_fold(int c) { int y; if (c) y = 1; return y; }
NI int c6_shift_fold(int n) { return (1 << n) >> n; }

int main(void) { g_sink = a5_switch(3) + n1_nonleaf(1, 2); return 0; }
NI int c5_spin(int x) { while (x) { } return 1; }
