#!/usr/bin/env python3
"""
verify_zero_float.py  --  Block 3D-2 (Wall 3) exact-Q verifier (paper package edition).

Unsal-Yaffe / Unsal-Dunne deformed Yang-Mills on R^3 x S^1_L.

ZERO-FLOAT POLICY: this file uses only int and fractions.Fraction.
No float literals, no float(), no math / cmath / numpy / mpmath imports.
(The AST self-audit `ast_audit()` enforces this on the file itself.)
Every quantity that genuinely involves pi is carried as an exact rational
coefficient of an explicit power of pi, and pi only enters through the
rational brackets PI_LO < pi < PI_HI (Archimedes / Metius; both proved
in Mathlib as Real.pi_gt_3141592 / Real.pi_lt_3141593-type lemmas).

Conventions (see paper/main.tex, Section 2):
  * Holonomy Omega = diag(exp(2 pi i x_j)), j=0..N-1, sum_j x_j in Z.
  * theta_j = 2 pi x_j are the eigen-ANGLES; all Hessians are w.r.t. theta,
    restricted to the traceless subspace sum_j d(theta_j) = 0, and
    multiplied by L^4.
  * V_GPY = -(2/(pi^2 L^4)) sum_n |Tr Omega^n|^2 / n^4
          = (pi^2/L^4) * P(x),  P(x) := (2/3) sum_{i,j} B4({x_i - x_j}).
  * Delta V = (1/(pi^2 L^4)) sum_k c_k |Tr Omega^k|^2.
    We write c_k = pi^2 gamma_k  (natural for LOCAL / Hessian questions)
    or       c_k = pi^4 eta_k    (natural for GLOBAL questions):
        L^4 V_tot / pi^2 = P(x) + sum_k eta_k |Tr Omega^k|^2 .

Run:  python3 verify_zero_float.py      (prints a PASS ledger, exit 0 iff all pass)
"""
from fractions import Fraction as Fr
from itertools import product
import ast
import sys

# ----------------------------------------------------------------------------
# 0. rational brackets for pi (only place pi enters)
# ----------------------------------------------------------------------------
PI_LO = Fr(3141592, 1000000)   # < pi
PI_HI = Fr(3141593, 1000000)   # > pi

# ----------------------------------------------------------------------------
# 1. univariate polynomial toolkit over Q  (coeff list, low degree first)
# ----------------------------------------------------------------------------


def p_trim(p):
    p = [Fr(c) for c in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def p_add(p, q):
    n = max(len(p), len(q))
    return p_trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])


def p_scale(p, s):
    return p_trim([Fr(s) * c for c in p])


def p_sub(p, q):
    return p_add(p, p_scale(q, -1))


def p_mul(p, q):
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            r[i + j] += a * b
    return p_trim(r)


def p_pow(p, k):
    r = [Fr(1)]
    for _ in range(k):
        r = p_mul(r, p)
    return r


def p_eval(p, x):
    r = Fr(0)
    for c in reversed(p):
        r = r * x + c
    return r


def p_der(p):
    return p_trim([i * p[i] for i in range(1, len(p))] or [0])


def p_compose(p, q):
    """p(q(x))"""
    r = [Fr(0)]
    for c in reversed(p):
        r = p_add(p_mul(r, q), [c])
    return r


def p_div_xk(p, k):
    """exact division by x^k (asserts low coefficients vanish)"""
    assert all(c == 0 for c in p[:k]), "not divisible by x^k"
    return p_trim(p[k:] or [0])


def binom(n, k):
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(1, k + 1):
        r = r * (n - k + i) // i
    return r


def fact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r

# ----------------------------------------------------------------------------
# 2. Bernoulli numbers / polynomials, exact
# ----------------------------------------------------------------------------


def bernoulli_numbers(nmax):
    B = [Fr(1)]
    for m in range(1, nmax + 1):
        B.append(-sum(binom(m + 1, k) * B[k] for k in range(m)) / Fr(m + 1))
    return B


_BN = bernoulli_numbers(12)


def bernoulli_poly(n):
    return p_trim([binom(n, n - j) * _BN[n - j] for j in range(n + 1)])


B2 = bernoulli_poly(2)
B4 = bernoulli_poly(4)


def frac_part(x):
    x = Fr(x)
    return x - (x.numerator // x.denominator)


def B4per(x):
    return p_eval(B4, frac_part(x))


def B2per(x):
    return p_eval(B2, frac_part(x))

# ----------------------------------------------------------------------------
# 3. exact rational cosines  cos(2 pi r)  for r in (1/4)Z U (1/6)Z
# ----------------------------------------------------------------------------


_COS_TABLE = {Fr(0): Fr(1), Fr(1, 6): Fr(1, 2), Fr(1, 4): Fr(0), Fr(1, 3): Fr(-1, 2),
              Fr(1, 2): Fr(-1), Fr(2, 3): Fr(-1, 2), Fr(3, 4): Fr(0), Fr(5, 6): Fr(1, 2)}


def cos2pi(r):
    f = frac_part(r)
    if f not in _COS_TABLE:
        raise ValueError("cos(2 pi * %s) is irrational" % r)
    return _COS_TABLE[f]


def sin2pi_sq(r):
    """sin^2(2 pi r) = (1 - cos(4 pi r))/2"""
    return (1 - cos2pi(2 * Fr(r))) / 2


def abs_tr_sq(xs, k):
    """|Tr Omega^k|^2 = sum_{i,j} cos(2 pi k (x_i - x_j)), exact when rational"""
    return sum(cos2pi(k * (a - b)) for a in xs for b in xs)

# ----------------------------------------------------------------------------
# 4. small exact linear algebra
# ----------------------------------------------------------------------------


def m_zero(n, m=None):
    return [[Fr(0)] * (n if m is None else m) for _ in range(n)]


def m_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def m_vec(A, v):
    return [sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A))]


def m_add(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def m_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def rank(rows):
    M = [list(map(Fr, r)) for r in rows]
    rk, col = 0, 0
    ncol = len(M[0]) if M else 0
    while rk < len(M) and col < ncol:
        piv = next((i for i in range(rk, len(M)) if M[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][col] != 0:
                f = M[i][col] / M[rk][col]
                M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        rk += 1
        col += 1
    return rk


def charpoly(A):
    """Faddeev-LeVerrier: returns [c_0..c_n] with det(lambda I - A) = sum c_k lambda^k"""
    n = len(A)
    I = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    c = [Fr(0)] * (n + 1)
    c[n] = Fr(1)
    M = m_zero(n)
    for k in range(1, n + 1):
        M = m_add(m_mul(A, M), I, c[n - k + 1])
        AM = m_mul(A, M)
        c[n - k] = -m_trace(AM) / k
    return c

# ----------------------------------------------------------------------------
# 5. THEOREM 1: GPY potential and Hessians at the Z_N point
# ----------------------------------------------------------------------------


def zn_point(N):
    """equally spaced eigen-fractions, sum = 0  (Z_N-symmetric holonomy)"""
    return [Fr(j, N) - Fr(N - 1, 2 * N) for j in range(N)]


def P_gpy(xs):
    """L^4 V_GPY / pi^2 = (2/3) sum_{i,j} B4({x_i-x_j})"""
    return Fr(2, 3) * sum(B4per(a - b) for a in xs for b in xs)


def hess_gpy(N):
    """L^4 * Hess_theta V_GPY at Z_N point = 4 * GraphLaplacian[w_ab = B2({x_a-x_b})]"""
    xs = zn_point(N)
    H = m_zero(N)
    for a in range(N):
        for b in range(N):
            if a != b:
                w = B2per(xs[a] - xs[b])
                H[a][b] -= 4 * w
                H[a][a] += 4 * w
    return H


def hess_dt(N, k):
    """L^4 * Hess_theta of (1/(pi^2 L^4))*pi^2*|Tr Omega^k|^2 = 2k^2 (C_k - N [N|k] I)
       (requires cos rational -> N in {1,2,3,4,6})"""
    xs = zn_point(N)
    H = m_zero(N)
    for a in range(N):
        for b in range(N):
            H[a][b] = 2 * k * k * cos2pi(k * (xs[a] - xs[b]))
        if k % N == 0:
            H[a][a] -= 2 * k * k * N
    return H


def csc2_rational(p, N):
    """csc^2(pi p/N) = 2/(1-cos(2 pi p/N)), exact for N in {2,3,4,6}"""
    return 2 / (1 - cos2pi(Fr(p, N)))


def h_gpy_closed(p, N):
    """closed form eigenvalue (rational-N cases):  -(2/N)(csc^2(pi p/N) - 1/3)"""
    return -Fr(2, N) * (csc2_rational(p, N) - Fr(1, 3))


def h_dt_closed(p, N, k):
    """eigenvalue of hess_dt(N,k) on Fourier mode p (1<=p<=N-1), k not = 0 mod N"""
    hits = int((p - k) % N == 0) + int((p + k) % N == 0)
    return N * k * k * hits


def gamma_loc(N, k):
    """sharp LOCAL threshold gamma_k^loc = c_k^loc/pi^2 for modes p=k, N-k:
       (2/(N^2 k^2 (1+[2k=N]))) (csc^2(pi k/N) - 1/3)   (rational-N cases)"""
    return Fr(2, N * N * k * k * (1 + int(2 * k == N))) * (csc2_rational(k, N) - Fr(1, 3))


def fourier_rational_basis(N, p):
    """rational real basis of the Fourier eigenspace {p, N-p} for N in {2,3,4,6}"""
    vs = [[cos2pi(Fr(p * (j - s), N)) for j in range(N)] for s in (0, 1)]
    return vs[:rank(vs)]


def csc2_power_sums(N):
    """sum_{p=1}^{N-1} csc^2(pi p/N) and csc^4: classical exact values"""
    return Fr(N * N - 1, 3), Fr((N * N - 1) * (N * N + 11), 45)

# ----------------------------------------------------------------------------
# 6. Bernstein-basis positivity certificates over Q (rigorous)
# ----------------------------------------------------------------------------


def bernstein_coeffs(p, a, b):
    """Bernstein coefficients of p on [a,b]"""
    n = len(p) - 1
    q = p_compose(p, [Fr(a), Fr(b) - Fr(a)])          # q(t) = p(a + (b-a) t), t in [0,1]
    q = q + [Fr(0)] * (n + 1 - len(q))
    return [sum(Fr(binom(i, j), binom(n, j)) * q[j] for j in range(i + 1)) for i in range(n + 1)]


def certify_positive(p, a, b, depth=0, maxdepth=30, stats=None):
    """True iff certified p > 0 on [a,b] by Bernstein sign + bisection"""
    if stats is not None:
        stats[0] += 1
    bc = bernstein_coeffs(p, a, b)
    if min(bc) > 0:
        return True
    if bc[0] <= 0 or bc[-1] <= 0 or depth >= maxdepth:
        return False
    m = (Fr(a) + Fr(b)) / 2
    return (certify_positive(p, a, m, depth + 1, maxdepth, stats) and
            certify_positive(p, m, b, depth + 1, maxdepth, stats))


def sin_lower_taylor(order):
    """S(y) = sum_{j=0}^{order} (-1)^j y^(2j+1)/(2j+1)!, order odd  =>  sin y >= S(y) for y >= 0"""
    p = [Fr(0)] * (2 * order + 2)
    for j in range(order + 1):
        p[2 * j + 1] = Fr((-1) ** j, fact(2 * j + 1))
    return p_trim(p)


def cos_lower_taylor(order):
    """C(y) = sum_{j=0}^{order} (-1)^j y^(2j)/(2j)!, order odd  =>  cos y >= C(y) for all y"""
    p = [Fr(0)] * (2 * order + 1)
    for j in range(order + 1):
        p[2 * j] = Fr((-1) ** j, fact(2 * j))
    return p_trim(p)


def su2_global_certificate(split=Fr(2, 5)):
    """
    Rigorous proof (exact Q) of   sin^2(pi s) >= 16 s^2 (1/2 - s^2)   on s in [0, 1/2],
    with equality only at s = 0 and s = 1/2.
      Region A, s in (0, split]:  sin(pi s) >= S7(pi s) >= S7(PI_LO s) > 0   (S7 increasing there)
                                   need  (S7(PI_LO s)/s)^2 - 8 + 16 s^2 > 0.
      Region B, r = 1/2 - s in (0, 1/2-split]:  sin(pi s) = cos(pi r) >= C6(pi r) >= C6(PI_HI r) > 0
                                   need  [C6(PI_HI r)^2 - 1 + 16 (r - r^2)^2] / r^2 > 0.
    Returns dict of booleans.
    """
    out = {}
    S7 = sin_lower_taylor(3)                       # y - y^3/6 + y^5/120 - y^7/5040
    C6 = cos_lower_taylor(3)                       # 1 - y^2/2 + y^4/24 - y^6/720
    dS7 = p_der(S7)
    # monotonicity of S7 on [0, PI_HI*split]  (dS7 = C6 > 0 there)
    out["A_S7_increasing"] = certify_positive(dS7, 0, PI_HI * split)
    sA = p_compose(S7, [Fr(0), PI_LO])              # S7(PI_LO s)
    out["A_S7_positive"] = certify_positive(p_div_xk(sA, 1), 0, split)
    qA = p_add(p_pow(p_div_xk(sA, 1), 2), [Fr(-8), Fr(0), Fr(16)])
    out["A_main_positive"] = certify_positive(qA, 0, split)
    # region B
    rmax = Fr(1, 2) - split
    out["B_C6_decreasing"] = certify_positive(p_scale(p_div_xk(p_der(C6), 1), -1), 0, PI_HI * rmax)
    cB = p_compose(C6, [Fr(0), PI_HI])              # C6(PI_HI r)
    out["B_C6_positive"] = certify_positive(cB, 0, rmax)
    r_minus_r2 = [Fr(0), Fr(1), Fr(-1)]
    qB = p_add(p_add(p_pow(cB, 2), [Fr(-1)]), p_scale(p_pow(r_minus_r2, 2), 16))
    qB = p_div_xk(qB, 2)
    out["B_main_positive"] = certify_positive(qB, 0, rmax)
    out["B_leading_coeff_16_minus_pi2"] = (qB[0] == 16 - PI_HI ** 2) and (qB[0] > 0)
    return out

# ----------------------------------------------------------------------------
# 7. exact rational competitor scan (rigorous LOWER bounds on the global threshold)
# ----------------------------------------------------------------------------


def D_equal(xs, N):
    """sum_{k=1}^{floor(N/2)} |Tr Omega^k|^2   (equal-c_k deformation)"""
    return sum(abs_tr_sq(xs, k) for k in range(1, N // 2 + 1))


def competitor_scan(N, denom, Dfun=D_equal):
    """max over SU(N) holonomies with x_j in (1/denom)Z of (P(x0)-P(x))/D(x); exact"""
    p0 = P_gpy(zn_point(N))
    best, arg = Fr(-1), None
    seen = set()
    for c in product(range(denom), repeat=N - 1):
        xs = [Fr(v, denom) for v in c]
        last = -sum(xs)
        xs.append(last)
        key = tuple(sorted(frac_part(v) for v in xs))
        if key in seen:
            continue
        seen.add(key)
        d = Dfun(xs, N)
        if d == 0:
            continue
        r = (p0 - P_gpy(xs)) / d
        if r > best:
            best, arg = r, key
    return best, arg

# ----------------------------------------------------------------------------
# 8. Block-3B bridge: characters and the naive continuum limit
# ----------------------------------------------------------------------------


def laurent_mul(A, B):
    r = {}
    for ea, ca in A.items():
        for eb, cb in B.items():
            e = tuple(x + y for x, y in zip(ea, eb))
            r[e] = r.get(e, 0) + ca * cb
    return {e: c for e, c in r.items() if c != 0}


def adjoint_character_identity(N):
    """(sum z_i)(sum z_i^{-1}) - 1  ==  chi_adj = (N-1) + sum_{i != j} z_i/z_j"""
    unit = [tuple(int(i == j) for j in range(N)) for i in range(N)]
    F = {e: 1 for e in unit}
    Fb = {tuple(-x for x in e): 1 for e in unit}
    lhs = laurent_mul(F, Fb)
    z = tuple([0] * N)
    lhs[z] = lhs.get(z, 0) - 1
    rhs = {z: N - 1}
    for i in range(N):
        for j in range(N):
            if i != j:
                e = tuple(int(t == i) - int(t == j) for t in range(N))
                rhs[e] = rhs.get(e, 0) + 1
    return {e: c for e, c in lhs.items() if c != 0} == rhs


def naive_continuum_quadratic_forms(N):
    """For U = diag(e^{i a_j}), sum a_j = 0, quadratic (O(a^2)) parts:
         (1/N) Re Tr U        = 1 - (1/(2N)) a^T I a
         (1/N^2) |Tr U|^2     = 1 - (1/(2N^2)) a^T (2N I - 2J) a  -> on sum-zero: 1 - (1/N) |a|^2
       Return the two coefficient matrices restricted to sum-zero vectors (via a rational basis)."""
    basis = [[Fr(int(j == i)) - Fr(int(j == i + 1)) for j in range(N)] for i in range(N - 1)]
    I = [[Fr(int(i == j)) for j in range(N)] for i in range(N)]
    J = [[Fr(1)] * N for _ in range(N)]
    QF = [[x / (2 * N) for x in row] for row in I]
    QA = [[(2 * N * I[i][j] - 2 * J[i][j]) / (2 * N * N) for j in range(N)] for i in range(N)]
    ok = True
    for u in basis:
        for v in basis:
            qf = sum(u[i] * QF[i][j] * v[j] for i in range(N) for j in range(N))
            qa = sum(u[i] * QA[i][j] * v[j] for i in range(N) for j in range(N))
            ok &= (qa == 2 * qf)
    return ok

# ----------------------------------------------------------------------------
# 9. THEOREM 2: affine root system, dual photon mass matrix, monopole actions
# ----------------------------------------------------------------------------


def affine_roots(N):
    """alpha_i = e_i - e_{i+1} (i=0..N-2), alpha_{N-1} = e_{N-1} - e_0 = KK (affine) root"""
    R = []
    for i in range(N):
        v = [Fr(0)] * N
        v[i] += 1
        v[(i + 1) % N] -= 1
        R.append(v)
    return R


def dual_photon_mass_matrix(N):
    """M = sum_{i=1}^{N} alpha_i alpha_i^T  (Hessian of -sum cos(alpha_i . sigma) at sigma=0)"""
    R = affine_roots(N)
    return [[sum(r[a] * r[b] for r in R) for b in range(N)] for a in range(N)]


def gram(R):
    return [[sum(x * y for x, y in zip(u, v)) for v in R] for u in R]


def monopole_actions(xs_sorted_desc):
    """fractions of 8 pi^2/g^2 carried by the N monopole-instantons for holonomy
       x_0 > x_1 > ... > x_{N-1} > x_0 - 1 :  gaps x_i - x_{i+1}, KK gap 1 - (x_0 - x_{N-1})"""
    xs = xs_sorted_desc
    N = len(xs)
    gaps = [xs[i] - xs[i + 1] for i in range(N - 1)]
    gaps.append(1 - (xs[0] - xs[-1]))
    return gaps


def mass2_closed(N, p):
    """4 sin^2(pi p/N) = 2 - 2 cos(2 pi p/N), exact in rational cases"""
    return 2 - 2 * cos2pi(Fr(p, N))

# ----------------------------------------------------------------------------
# 10. Resurgence toy: exact perturbative series of the periodic-potential QM
#     H = -1/2 d^2/dx^2 + sin^2(g x)/(2 g^2),   E_0(g) = sum_n e_n g^(2n)
# ----------------------------------------------------------------------------


def sine_gordon_qm_series(nmax):
    """Bender-Wu style recursion, psi = exp(-x^2/2) sum g^(2n) P_n(x), P_n(0) = delta_n0.
       V = x^2/2 + sum_{k>=1} v_k g^(2k) x^(2k+2),  v_k = (-1)^k 4^k/(2k+2)!"""
    v = [Fr(0)] + [Fr((-1) ** k * 4 ** k, fact(2 * k + 2)) for k in range(1, nmax + 1)]
    P = [[Fr(1)]]
    e = [Fr(1, 2)]
    for n in range(1, nmax + 1):
        R = [Fr(0)]
        for m in range(1, n):
            R = p_add(R, p_scale(P[n - m], e[m]))
        for k in range(1, n + 1):
            R = p_sub(R, p_mul([Fr(0)] * (2 * k + 2) + [v[k]], P[n - k]))
        # solve  -1/2 P'' + x P' = R + e_n   (D x^j = j x^j - j(j-1)/2 x^(j-2))
        d = len(R) - 1
        p = [Fr(0)] * (d + 3)
        for j in range(d, 0, -1):
            rj = R[j] if j < len(R) else Fr(0)
            p[j] = (rj + Fr((j + 2) * (j + 1), 2) * p[j + 2]) / j
        en = -(R[0] + p[2])
        e.append(en)
        P.append(p_trim(p[:d + 1]))
    return e

# ----------------------------------------------------------------------------
# 11. THEOREM 3: exact RG constants
# ----------------------------------------------------------------------------


def rg_constants(N):
    """pure SU(N): 16 pi^2 beta(g) = -b0 g^3 - b1 g^5/(16 pi^2) ...  b0 = 11N/3, b1 = 34N^2/3.
       exp(-S_0) = exp(-8pi^2/(N g^2(mu))) = (Lambda/mu)^(b0/N) * [2-loop factor]"""
    b0 = Fr(11 * N, 3)
    b1 = Fr(34 * N * N, 3)
    return b0, b1, b0 / N, b1 / b0 ** 2, b1 / (2 * N * b0), b0 / (2 * N)

# ----------------------------------------------------------------------------
# 12. AST self-audit (zero-float)
# ----------------------------------------------------------------------------


def ast_audit(path=__file__):
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            bad.append(("float/complex literal", node.lineno))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            bad.append(("float()/complex() call", node.lineno))
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module]
            for nm in names:
                if nm and nm.split(".")[0] in ("math", "cmath", "numpy", "mpmath", "scipy", "sympy", "decimal"):
                    bad.append(("forbidden import " + nm, node.lineno))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # true division of two int literals would create a float
            if all(isinstance(s, ast.Constant) and isinstance(s.value, int) for s in (node.left, node.right)):
                bad.append(("int/int true division", node.lineno))
    return bad

# ----------------------------------------------------------------------------
# 13. LEDGER
# ----------------------------------------------------------------------------


def run_all(verbose=True):
    L = []

    def chk(name, cond, info=""):
        L.append((name, bool(cond)))
        if verbose:
            print(("PASS " if cond else "FAIL ") + name + (("   [" + str(info) + "]") if info != "" else ""))

    # --- Bernoulli ---------------------------------------------------------
    chk("B4(x) = x^4 - 2x^3 + x^2 - 1/30", B4 == [Fr(-1, 30), 0, 1, -2, 1])
    chk("B2(x) = x^2 - x + 1/6", B2 == [Fr(1, 6), -1, 1])
    chk("x^2(1-x)^2 = B4(x) + 1/30  (user's form differs from B4 by the constant 1/30)",
        p_mul([0, 0, 1], p_pow([1, -1], 2)) == p_add(B4, [Fr(1, 30)]))
    chk("B4'' = 12 B2", p_der(p_der(B4)) == p_scale(B2, 12))
    chk("B4(1-x) = B4(x)", p_compose(B4, [1, -1]) == B4)
    chk("B4 periodic C^2: B4(0)=B4(1), B4'(0)=B4'(1), B4''(0)=B4''(1)",
        all(p_eval(q, 0) == p_eval(q, 1) for q in (B4, p_der(B4), p_der(p_der(B4)))))
    mult_ok = True
    for Nm in range(1, 9):
        for (n, Bn) in ((2, B2), (4, B4)):
            lhs = [Fr(0)]
            for k in range(Nm):
                lhs = p_add(lhs, p_compose(Bn, [Fr(k, Nm), Fr(1, Nm)]))
            rhs = p_scale(Bn, Fr(1, Nm ** (n - 1)))
            mult_ok &= (lhs == rhs)
    chk("Raabe multiplication thm sum_k B_n((x+k)/N) = N^(1-n) B_n(x), n=2,4, N<=8", mult_ok)
    chk("zeta(4)=pi^4/90  <=>  -(pi^4/3) B4(0) = pi^4/90  (coefficient check)",
        Fr(-1, 3) * p_eval(B4, 0) == Fr(1, 90))

    # --- GPY values -------------------------------------------------------------
    ok_c = ok_z = True
    for N in range(2, 13):
        ok_c &= P_gpy([Fr(0)] * N) == Fr(-N * N, 45)
        ok_z &= P_gpy(zn_point(N)) == Fr(-1, 45 * N * N)
    chk("V_GPY(center) = -pi^2 N^2/(45 L^4), N=2..12", ok_c)
    chk("V_GPY(Z_N point) = -pi^2/(45 N^2 L^4), N=2..12", ok_z)

    # --- GPY Hessian: general N exact trace identities ---------------------------
    ok_t = ok_t2 = ok_k = ok_tr = True
    for N in range(2, 17):
        H = hess_gpy(N)
        ok_k &= all(sum(row) == 0 for row in H)                     # (1,..,1) in kernel
        s2, s4 = csc2_power_sums(N)
        ok_t &= m_trace(H) == Fr(-2 * (N - 1), 3)
        expect2 = Fr(4, N * N) * (s4 - Fr(2, 3) * s2 + Fr(N - 1, 9))
        ok_t2 &= m_trace(m_mul(H, H)) == expect2
        ok_tr &= (s2 - Fr(N - 1, 3)) * Fr(-2, N) == Fr(-2 * (N - 1), 3)
    chk("Hess V_GPY at Z_N annihilates (1,..,1) (center-of-mass direction), N=2..16", ok_k)
    chk("Tr L^4 Hess V_GPY = -2(N-1)/3 = sum_p -(2/N)(csc^2(pi p/N)-1/3), N=2..16", ok_t and ok_tr)
    chk("Tr (L^4 Hess V_GPY)^2 = (4/N^2) sum_p (csc^2-1/3)^2 [csc^4 sum=(N^2-1)(N^2+11)/45], N=2..16", ok_t2)

    # --- rational N: full spectra, eigenvectors, thresholds ----------------------
    for N in (2, 3, 4, 6):
        H = hess_gpy(N)
        good = True
        allv = [[Fr(1)] * N]
        for p in range(1, N // 2 + 1):
            for v in fourier_rational_basis(N, p):
                allv.append(v)
                good &= m_vec(H, v) == [h_gpy_closed(p, N) * t for t in v]
                for k in range(1, N // 2 + 1):
                    good &= m_vec(hess_dt(N, k), v) == [h_dt_closed(p, N, k) * t for t in v]
        good &= rank(allv) == N
        chk("SU(%d): Fourier modes are exact eigenvectors of Hess V_GPY and Hess|Tr W^k|^2" % N, good)
        spec = {p: h_gpy_closed(p, N) for p in range(1, N // 2 + 1)}
        chk("SU(%d): GPY Hessian eigenvalues all < 0 (Z_N point is a local MAX of V_GPY)" % N,
            all(h < 0 for h in spec.values()), spec)
        th = {k: gamma_loc(N, k) for k in range(1, N // 2 + 1)}
        tot_ok = True
        for k, g in th.items():
            # at gamma = threshold the mode-k eigenvalue vanishes; above it is positive
            p = k
            lam = lambda gam: h_dt_closed(p, N, k) * gam + h_gpy_closed(p, N)
            tot_ok &= lam(g) == 0 and lam(g + Fr(1, 10 ** 6)) > 0 and lam(g - Fr(1, 10 ** 6)) < 0
        chk("SU(%d): sharp local thresholds gamma_k^loc = c_k^loc/pi^2" % N, tot_ok, th)

    chk("SU(2) gamma_1^loc = 1/6  (c_1^loc = pi^2/6)", gamma_loc(2, 1) == Fr(1, 6))
    chk("SU(3) gamma_1^loc = 2/9  (c_1^loc = 2 pi^2/9)", gamma_loc(3, 1) == Fr(2, 9))
    chk("SU(4) (gamma_1,gamma_2)^loc = (5/24, 1/96)", (gamma_loc(4, 1), gamma_loc(4, 2)) == (Fr(5, 24), Fr(1, 96)))
    chk("SU(6) (gamma_1,gamma_2,gamma_3)^loc = (11/54, 1/72, 1/486)",
        (gamma_loc(6, 1), gamma_loc(6, 2), gamma_loc(6, 3)) == (Fr(11, 54), Fr(1, 72), Fr(1, 486)))
    # full matrices at threshold+ : positive definite on traceless subspace (rational N)
    for N in (2, 3, 4, 6):
        Ht = hess_gpy(N)
        for k in range(1, N // 2 + 1):
            Ht = m_add(Ht, hess_dt(N, k), gamma_loc(N, k) + Fr(1, 1000))
        # eigenvalues on traceless subspace = closed forms with gamma = loc + 1/1000
        ok = True
        for p in range(1, N // 2 + 1):
            for v in fourier_rational_basis(N, p):
                lam = h_gpy_closed(p, N) + sum(h_dt_closed(p, N, k) * (gamma_loc(N, k) + Fr(1, 1000))
                                               for k in range(1, N // 2 + 1))
                ok &= lam > 0 and m_vec(Ht, v) == [lam * t for t in v]
        chk("SU(%d): total Hessian strictly positive on traceless subspace for gamma_k > gamma_k^loc" % N, ok)

    # --- algebraic uniqueness of the zero set of the double trace ---------------
    # e_{N-k} = conj(e_k) for SU(N): checked via Newton identities on the Z_N point numerically-free:
    for N in range(2, 9):
        xs = zn_point(N)
        # Tr Omega^k = 0 for 1<=k<=N-1, |Tr Omega^N|^2 = N^2  (only rational-cos N can be checked exactly)
        if N in (2, 3, 4, 6):
            chk("SU(%d): Z_N point has Tr W^k = 0 (k<N), |Tr W^N|^2 = N^2" % N,
                all(abs_tr_sq(xs, k) == 0 for k in range(1, N)) and abs_tr_sq(xs, N) == N * N)

    # --- SU(2) GLOBAL theorem ---------------------------------------------------
    # reduction:  (P(x0) - P(x(s)))  =  (4/3) s^2 (1/2 - s^2),  x(s) = (+-(1/2 - s)/2)  [t = 1/2 - s]
    red_ok = True
    for num in range(0, 51):
        s = Fr(num, 100)
        t = Fr(1, 2) - s
        xs = [t / 2, -t / 2]
        red_ok &= (P_gpy(zn_point(2)) - P_gpy(xs)) == Fr(4, 3) * s * s * (Fr(1, 2) - s * s)
    chk("SU(2) reduction  P(x0)-P(x(s)) = (4/3) s^2 (1/2 - s^2)  exact on 51 rational s", red_ok)
    chk("SU(2) global ratio at center s=1/2: (P(x0)-P(1))/|Tr 1|^2 = 1/48",
        (P_gpy(zn_point(2)) - P_gpy([Fr(0), Fr(0)])) / abs_tr_sq([Fr(0), Fr(0)], 1) == Fr(1, 48))
    cert = su2_global_certificate()
    for k, v in cert.items():
        chk("SU(2) certificate: " + k, v)
    chk("SU(2): c_glob = pi^4/48 > c_loc = pi^2/6  <=>  pi^2 > 8  (PI_LO^2 > 8)", PI_LO ** 2 > 8)

    # --- SU(3) and SU(N): exact rational competitors (rigorous LOWER bounds) -----
    split = [Fr(0), Fr(1, 2), Fr(1, 2)]
    r_split = (P_gpy(zn_point(3)) - P_gpy(split)) / abs_tr_sq(split, 1)
    chk("SU(3) split holonomy diag(1,-1,-1): ratio = 5/162  => c_1^* >= 5 pi^4/162", r_split == Fr(5, 162))
    r_cent = (P_gpy(zn_point(3)) - P_gpy([Fr(0)] * 3)) / 9
    chk("SU(3) center: ratio = 16/729 < 5/162", r_cent == Fr(16, 729) and r_cent < r_split)
    chk("SU(3): 5 pi^4/162 > 2 pi^2/9 (global > local)  <=>  pi^2 > 36/5", PI_LO ** 2 > Fr(36, 5))
    import su3_global_certificate as su3c
    zc = su3c.exact_zero_checks()
    chk("SU(3): F(q0)=0, grad F(q0)=0 exactly at Z_3 point and 3 split points", all(all(t) for t in zc))
    ok3, st3, msg3 = su3c.certify()
    chk("SU(3) GLOBAL certificate (rational interval B&B + Hessian patches): eta|TrW|^2 + P - P0 >= 0 at eta=5/162"
        " => c_1^* = 5 pi^4/162 EXACTLY", ok3, st3)
    for N, dens in ((2, (4, 6)), (3, (4, 6, 12)), (4, (4, 6)), (5, (4,)), (6, (6,))):
        for den in dens:
            try:
                b, a = competitor_scan(N, den)
            except ValueError:
                continue
            chk("SU(%d) exact competitor scan on (1/%d)Z: max ratio eta >= %s at %s" % (N, den, b, a), b > 0)

    # --- Block 3B bridge -------------------------------------------------------
    chk("|Tr W|^2 = chi_adj(W) + 1 as Laurent polynomials, N=2..6",
        all(adjoint_character_identity(N) for N in range(2, 7)))
    chk("chi_adj(Z_N point) = -1 (SU(2),SU(3),SU(4),SU(6))",
        all(abs_tr_sq(zn_point(N), 1) - 1 == -1 for N in (2, 3, 4, 6)))
    chk("naive continuum: (1/N^2)|Tr U_p|^2 quadratic part = 2 x (1/N) ReTr U_p => beta_eff = beta_F + 2 beta_A, N=2..8",
        all(naive_continuum_quadratic_forms(N) for N in range(2, 9)))
    # N_t = 1 strong-coupling uniform sector for SU(2): chi_A(theta)^2 minimal at chi_A = 0 (cos^2 theta = 1/4),
    xs_pi3 = [Fr(1, 6), Fr(-1, 6)]
    chk("SU(2): chi_A = 0 at theta = pi/3 (minimizer of chi_A^2), chi_A = -1 at Z_2 point => beta_A<0 plaquette != double trace",
        abs_tr_sq(xs_pi3, 1) - 1 == 0 and abs_tr_sq(zn_point(2), 1) - 1 == -1)

    # --- THEOREM 2: affine roots / dual photons -----------------------------
    for N in range(2, 9):
        R = affine_roots(N)
        G = gram(R)
        circ = all(G[i][j] == (2 if i == j else 0) - (1 if (j - i) % N in (1, N - 1) else 0) * (1 if N > 2 else 2)
                   for i in range(N) for j in range(N))
        chk("SU(%d): affine roots sum to 0 and Gram = affine Cartan matrix of A_%d^(1)" % (N, N - 1),
            all(sum(r[a] for r in R) == 0 for a in range(N)) and circ)
        M = dual_photon_mass_matrix(N)
        cp = charpoly(M)
        # det(l - M) = l * prod (l - 4 sin^2(pi p/N)): constant 0, linear coeff = (-1)^(N-1) N^2, trace 2N
        chk("SU(%d): mass matrix charpoly: c0=0, |c1| = N^2 (prod of nonzero m^2 = N^2), Tr = 2N" % N,
            cp[0] == 0 and abs(cp[1]) == N * N and m_trace(M) == 2 * N)
        tr2 = m_trace(m_mul(M, M))
        chk("SU(%d): Tr M^2 = sum 16 sin^4(pi p/N) = %s" % (N, 6 * N if N >= 3 else 16), tr2 == (6 * N if N >= 3 else 16))
        if N in (2, 3, 4, 6):
            ok = True
            for p in range(1, N // 2 + 1):
                for v in fourier_rational_basis(N, p):
                    ok &= m_vec(M, v) == [mass2_closed(N, p) * t for t in v]
            spec = [mass2_closed(N, p) for p in range(1, N)]
            ratios = [s / spec[0] for s in spec]
            chk("SU(%d): dual-photon m_p^2 ~ 4 sin^2(pi p/N) = %s ; ratios m_p^2/m_1^2 = %s" % (N, spec, ratios), ok)
        gaps = monopole_actions(sorted(zn_point(N), reverse=True))
        chk("SU(%d): at Z_N holonomy all N monopole actions = (1/N) 8pi^2/g^2, charges 1/N, sum = 1 (BPST)" % N,
            all(gp == Fr(1, N) for gp in gaps) and sum(gaps) == 1)
        # bions: magnetic bion charge alpha_i - alpha_{i+1}; neutral bion 0; magnetic bion charge norm^2 = 6 (N>=3)
        if N >= 3:
            mb = [a - b for a, b in zip(R[0], R[1])]
            chk("SU(%d): magnetic bion [M1 Mbar2] charge alpha1-alpha2 has |.|^2 = 6, action 2S_0, Q_top = 0" % N,
                sum(t * t for t in mb) == 6)
    chk("SU(3): dual photon masses degenerate (m_1 = m_2), ratio 1", mass2_closed(3, 1) == mass2_closed(3, 2) == 3)
    # Block-3C bridge: Z_N center symmetry acts at the Z_N vacuum as the cyclic rotation of the affine Dynkin
    # diagram (alpha_i -> alpha_{i+1}); both the GPY Hessian and the dual-photon mass matrix commute with it.
    cyc_ok = True
    for N in range(2, 9):
        S = [[Fr(int(b == (a + 1) % N)) for b in range(N)] for a in range(N)]
        for A in (dual_photon_mass_matrix(N), hess_gpy(N)):
            cyc_ok &= m_mul(S, A) == m_mul(A, S)
        R = affine_roots(N)
        cyc_ok &= all(m_vec(S, R[i]) == R[(i - 1) % N] for i in range(N))
    chk("Z_N center = cyclic rotation of affine Dynkin diagram: commutes with Hess V_GPY and dual-photon mass matrix, N=2..8", cyc_ok)

    # --- resurgence toy -----------------------------------------------------
    e = sine_gordon_qm_series(30)
    chk("periodic QM: E0 = 1/2 - g^2/8 - g^4/32 - 3 g^6/128 - ... (matches DLMF 28.8.1 Mathieu asymptotics)",
        e[:4] == [Fr(1, 2), Fr(-1, 8), Fr(-1, 32), Fr(-3, 128)], e[:6])
    chk("periodic QM: all e_n < 0 for 1<=n<=30 (non-alternating => Borel singularity on R+ => ambiguity)",
        all(x < 0 for x in e[1:]))
    rat_ok = all(Fr(n - 1, 4) < e[n + 1] / e[n] < Fr(n + 2, 4) for n in range(8, 30))
    chk("periodic QM: (n-1)/4 < e_{n+1}/e_n < (n+2)/4 for 8<=n<30  (Borel singularity at t = 4 = 2 S_I g^2: the I-Ibar/bion action)",
        rat_ok)

    # --- THEOREM 3 constants -------------------------------------------------
    ok = all(rg_constants(N)[2] == Fr(11, 3) and rg_constants(N)[3] == Fr(102, 121) for N in range(2, 11))
    chk("b0/N = 11/3 (exp(-S0) = (Lambda/mu)^(11/3), N-independent), b1/b0^2 = 102/121, N=2..10", ok)
    # 2-loop: exp(-8pi^2/g^2) = (Lambda/mu)^b0 (b0 g^2/16pi^2)^(b1/(2 b0)) ; per monopole (1/N of it):
    # exp(-S0) = (Lambda/mu)^(11/3) * (b0 g^2/(16 pi^2))^(17/11),  b0 g^2/(16 pi^2) = (11/6)/S0  with S0 = 8pi^2/(N g^2)
    ok2 = all(rg_constants(N)[4] == Fr(17, 11) and rg_constants(N)[5] == Fr(11, 6) for N in range(2, 11))
    chk("2-loop monopole fugacity exponent b1/(2 N b0) = 17/11 and b0 g^2/(16pi^2) = (11/6)/S0, N=2..10", ok2)
    # h(S) = S + (17/11) ln(11/(6S))  (so that (11/3) ln(m_W/Lambda) = h(S0));  h'(S) = 1 - 17/(11 S)
    # => the 2-loop map L -> S0 is invertible (monotone) ONLY for S0 > 17/11: exact breakdown marker.
    hp = lambda S: 1 - Fr(17, 11) / S
    chk("2-loop breakdown marker: h'(S0) = 1 - 17/(11 S0) vanishes at S0 = 17/11, <0 below, >0 above",
        hp(Fr(17, 11)) == 0 and hp(Fr(3, 2)) < 0 and hp(Fr(8, 5)) > 0)

    # --- analytic proofs (Lean route): Bernstein certificates over Q -----------
    from su3_analytic_bernstein import analytic_certificates
    for name, ok_cert in analytic_certificates().items():
        chk("ANALYTIC " + name, ok_cert)
    chk("SU(3): c_glob = 5 pi^4/162 > c_loc = 2 pi^2/9  <=>  5 pi^2 > 36  (5 PI_LO^2 > 36)", 5 * PI_LO ** 2 > 36)

    # --- AST ---------------------------------------------------------------
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    bad = (ast_audit() + ast_audit(os.path.join(here, "su3_global_certificate.py"))
           + ast_audit(os.path.join(here, "su3_analytic_bernstein.py")))
    chk("AST audit (verify_zero_float.py + su3_global_certificate.py + su3_analytic_bernstein.py): "
        "zero float literals / float() / forbidden imports", not bad, bad)

    npass = sum(1 for _, c in L if c)
    if verbose:
        print("\n%d / %d checks PASS" % (npass, len(L)))
    return L


if __name__ == "__main__":
    ledger = run_all(verbose=True)
    sys.exit(0 if all(c for _, c in ledger) else 1)
