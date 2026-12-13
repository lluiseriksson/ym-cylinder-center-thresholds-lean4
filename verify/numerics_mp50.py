#!/usr/bin/env python3
"""
numerics_mp50.py -- CATEGORY (ii): 50-digit numerical checks where transcendental
constants (pi, zeta(4), csc^2 at irrational angles, logs) enter.  NOT part of the zero-float
verifier; mpmath at mp.dps = 50.

Sections
  N1  Fourier/Bernoulli:  sum_n cos(2 pi n x)/n^4 = -(pi^4/3) B4({x})  at irrational/rational x
  N2  GPY Hessian at Z_N:  numerical eigenvalues of 4*Lap[B2]  vs  -(2/N)(csc^2(pi p/N) - 1/3), N=2..9
  N3  thresholds in decimals: c_k^loc = pi^2 gamma_k^loc ; SU(2) c* = pi^4/48 ; SU(3) c* = 5 pi^4/162
  N4  SU(3) global sup of (P(x0)-P(x))/|Tr W|^2 over the alcove: dense grid + 50-digit Newton refinement
  N5  resurgence toy: large-order ratio of the exact periodic-QM series -> Borel singularity at 4 = 2 S_I g^2
  N6  Theorem 3 breakdown table: 1-loop & 2-loop S_0(N L Lambda), fugacity, diluteness
  N7  analytic route (Lean proof): 50-digit check of the Weyl-sector decomposition and of the
      three lemmas (SU(2) lemma, line lemma, bracket lemma) on a deterministic rational grid
"""
from fractions import Fraction as Fr
import mpmath as mp

mp.mp.dps = 50


def B4(x):
    x = x - mp.floor(x)
    return x**4 - 2 * x**3 + x**2 - mp.mpf(1) / 30


def B2(x):
    x = x - mp.floor(x)
    return x**2 - x + mp.mpf(1) / 6


def N1():
    out = []
    for x in [mp.sqrt(2) - 1, mp.mpf(1) / 7, mp.e - 2, mp.mpf(1) / 2]:
        lhs = mp.nsum(lambda n: mp.cos(2 * mp.pi * n * x) / n**4, [1, mp.inf])
        rhs = -(mp.pi**4 / 3) * B4(x)
        out.append((mp.nstr(x, 12), mp.nstr(abs(lhs - rhs), 5)))
    z4 = mp.zeta(4) - mp.pi**4 / 90
    return out, mp.nstr(abs(z4), 5)


def P_gpy(xs):
    return mp.mpf(2) / 3 * sum(B4(a - b) for a in xs for b in xs)


def N2():
    rows = []
    for N in range(2, 10):
        xs = [mp.mpf(j) / N for j in range(N)]
        H = mp.zeros(N, N)
        for a in range(N):
            for b in range(N):
                if a != b:
                    w = B2(xs[a] - xs[b])
                    H[a, b] -= 4 * w
                    H[a, a] += 4 * w
        ev = sorted(mp.eigsy(H)[0])
        closed = sorted([mp.mpf(0)] + [-(mp.mpf(2) / N) * (1 / mp.sin(mp.pi * p / N)**2 - mp.mpf(1) / 3) for p in range(1, N)])
        err = max(abs(u - v) for u, v in zip(ev, closed))
        # also check against the raw (non-Bernoulli) series Hessian: -(2/pi^2) sum_n ... (mode p)
        p = 1
        series = -(mp.mpf(2) / mp.pi**2) * (N * mp.nsum(lambda n: 1 / (p + n * N)**2, [-mp.inf, mp.inf]) - 2 * N * mp.zeta(2) / N**2)
        h1 = -(mp.mpf(2) / N) * (1 / mp.sin(mp.pi / N)**2 - mp.mpf(1) / 3)
        rows.append((N, mp.nstr(err, 5), mp.nstr(abs(series - h1), 5)))
    return rows


def gamma_loc(N, k):
    return (mp.mpf(2) / (N * N * k * k * (1 + (1 if 2 * k == N else 0)))) * (1 / mp.sin(mp.pi * k / N)**2 - mp.mpf(1) / 3)


def N3():
    rows = []
    for N in range(2, 9):
        rows.append((N, [mp.nstr(mp.pi**2 * gamma_loc(N, k), 20) for k in range(1, N // 2 + 1)]))
    return rows, mp.nstr(mp.pi**4 / 48, 50), mp.nstr(mp.pi**2 / 6, 50), mp.nstr(5 * mp.pi**4 / 162, 50), mp.nstr(2 * mp.pi**2 / 9, 50)


def su3_ratio(a, b):
    xs = [mp.mpf(0), -a, -a - b]          # gaps a, b, 1-a-b
    D = 3 + 2 * (mp.cos(2 * mp.pi * a) + mp.cos(2 * mp.pi * b) + mp.cos(2 * mp.pi * (a + b)))
    P0 = -mp.mpf(1) / 405
    if D == 0:
        return mp.mpf(0), D
    return (P0 - P_gpy(xs)) / D, D


def N4(M=240):
    import itertools
    best = []
    with mp.workdps(20):
        for i, j in itertools.product(range(M + 1), repeat=2):
            if i + j > M:
                continue
            a, b = mp.mpf(i) / M, mp.mpf(j) / M
            r, D = su3_ratio(a, b)
            if D < mp.mpf(10)**-12:
                continue
            best.append((r, i, j))
    best.sort(reverse=True)
    top = best[:6]
    refined = []
    for r, i, j in top:
        a0, b0 = mp.mpf(i) / M, mp.mpf(j) / M
        f = lambda a, b: su3_ratio(a, b)[0]
        try:
            g = lambda a, b: [mp.diff(lambda t: f(t, b), a), mp.diff(lambda t: f(a, t), b)]
            sol = mp.findroot(g, (a0 + mp.mpf(10)**-3, b0 + mp.mpf(10)**-3))
            val = f(sol[0], sol[1])
            refined.append((mp.nstr(val, 50), mp.nstr(sol[0], 15), mp.nstr(sol[1], 15)))
        except Exception as ex:   # boundary maxima: evaluate exactly at the grid point
            refined.append((mp.nstr(f(a0, b0), 50), mp.nstr(a0, 15), mp.nstr(b0, 15), "boundary/" + type(ex).__name__))
    return [(mp.nstr(r, 20), i, j) for r, i, j in top], refined, mp.nstr(mp.mpf(5) / 162, 50)


def N5(nmax=60):
    from verify_zero_float import sine_gordon_qm_series
    e = sine_gordon_qm_series(nmax)
    # r_n = 4 e_{n+1}/e_n - n  -> beta  ;  ratio e_{n+1}/(n e_n) -> 1/4
    r = [mp.mpf(4) * mp.mpf(e[n + 1].numerator) / e[n + 1].denominator / (mp.mpf(e[n].numerator) / e[n].denominator) - n
         for n in range(1, nmax)]
    # Richardson extrapolation of r_n in 1/n (order 6)
    def richardson(seq, n0, order):
        s = mp.mpf(0)
        for k in range(order + 1):
            n = n0 + k
            s += seq[n - 1] * (n ** order) * (-1) ** (k + order) / (mp.factorial(k) * mp.factorial(order - k))
        return s
    beta = richardson(r, nmax - 12, 10)
    return mp.nstr(r[-1], 15), mp.nstr(beta, 15)


def N6():
    rows = []
    for N in (2, 3):
        for S0 in [mp.mpf(1), mp.mpf(2), mp.mpf(4), mp.mpf(8), mp.mpf(16)]:
            one_loop = 2 * mp.pi * mp.e ** (-mp.mpf(3) / 11 * S0)
            two_loop = 2 * mp.pi * mp.e ** (-mp.mpf(3) / 11 * (S0 + mp.mpf(17) / 11 * mp.log(mp.mpf(11) / (6 * S0))))
            rows.append((N, mp.nstr(S0, 3), mp.nstr(one_loop / N, 8), mp.nstr(two_loop / N, 8),
                         mp.nstr(mp.e**(-S0), 6), mp.nstr(S0**2 * mp.e**(-S0), 6)))
    return rows


def N7(M=60):
    """Weyl sector t = min gap, d = g1 - g2.  Returns (max |decomposition error|, min slack of the
    SU(2) lemma, min slack of the line lemma, min of the bracket, min of F) over the grid."""
    pi = mp.pi
    err = mp.mpf(0)
    s_su2 = mp.inf
    s_line = mp.inf
    s_br = mp.inf
    fmin = mp.inf
    for i in range(M + 1):
        s = mp.mpf(i) / (2 * M)
        s_su2 = min(s_su2, mp.sin(pi * s)**2 - 16 * s**2 * (mp.mpf(1) / 2 - s**2))
    for i in range(M + 1):
        t = mp.mpf(i) / (3 * M)
        C = mp.cos(pi * t)
        R = (1 - 3 * t)**2 * (5 + 30 * t - 27 * t**2) / 5
        s_line = min(s_line, (2 * C - 1)**2 - R)
        for j in range(-M, M + 1):
            d = (1 - 3 * t) * mp.mpf(j) / M
            g1, g2 = (1 - t + d) / 2, (1 - t - d) / 2
            S = mp.sin(pi * d / 2)**2
            Fdir = (mp.mpf(5) / 162 * (3 + 2 * (mp.cos(2 * pi * g1) + mp.cos(2 * pi * g2) + mp.cos(2 * pi * t)))
                    + mp.mpf(2) / 3 * (3 * B4(mp.mpf(0)) + 2 * (B4(g1) + B4(g2) + B4(t))) + mp.mpf(1) / 405)
            Fdec = (mp.mpf(5) / 162 * ((2 * C - 1)**2 + 8 * C * S) - mp.mpf(5) / 162 * R
                    + (t**2 - mp.mpf(1) / 3) * d**2 + d**4 / 6)
            err = max(err, abs(Fdir - Fdec))
            fmin = min(fmin, Fdir)
            s_br = min(s_br, mp.mpf(20) / 81 * C * (2 - d**2) + t**2 - mp.mpf(1) / 3 + d**2 / 6)
    return mp.nstr(err, 5), mp.nstr(s_su2, 5), mp.nstr(s_line, 5), mp.nstr(s_br, 12), mp.nstr(fmin, 5)


if __name__ == "__main__":
    print("N1 Fourier-Bernoulli |lhs-rhs|:", N1())
    print("N2 GPY Hessian eigen error (N, matrix-vs-closed, series-vs-closed):")
    for row in N2():
        print("   ", row)
    rows, c2g, c2l, c3g, c3l = N3()
    print("N3 local thresholds c_k^loc (decimals):")
    for row in rows:
        print("   ", row)
    print("   SU(2) c* global = pi^4/48 =", c2g)
    print("   SU(2) c  local  = pi^2/6  =", c2l)
    print("   SU(3) c* global = 5pi^4/162 =", c3g)
    print("   SU(3) c  local  = 2pi^2/9 =", c3l)
    top, refined, exact = N4()
    print("N4 SU(3) alcove grid top ratios:", top)
    print("   refined:", refined)
    print("   5/162   =", exact)
    print("N5 periodic-QM large order: r_59 = 4 e_60/e_59 - 59 =", N5()[0], "; Richardson beta =", N5()[1])
    Ss = mp.mpf(17) / 11
    nlam = 2 * mp.pi * mp.e ** (-mp.mpf(3) / 11 * (Ss + Ss * mp.log(mp.mpf(11) / (6 * Ss))))
    print("N6a 2-loop invertibility edge S0 = 17/11: N L Lambda_max =", mp.nstr(nlam, 30),
          "; SU(2) L Lambda <", mp.nstr(nlam / 2, 12), "; SU(3) L Lambda <", mp.nstr(nlam / 3, 12))
    print("N6 breakdown table (N, S0, L*Lambda 1-loop, L*Lambda 2-loop, e^-S0, S0^2 e^-S0):")
    for row in N6():
        print("   ", row)
    e7 = N7()
    print("N7 analytic route: max |F_direct - F_decomposed| =", e7[0], "; min slack SU(2) lemma =", e7[1],
          "; min slack line lemma =", e7[2], "; min bracket =", e7[3], "; min F on sector grid (attained at the exact zeros, value 0 up to 50-digit rounding) =", e7[4])
