#!/usr/bin/env python3
"""
su3_analytic_bernstein.py -- ZERO-FLOAT Bernstein certificates for the ANALYTIC proofs of the
two global thresholds (the proofs that are formalized in lean/Wall3D2/TrigBounds.lean).

Every polynomial inequality that the Lean proof discharges with `nlinarith` is re-proved here
independently, over Q, by non-negativity of Bernstein coefficients (with bisection), and every
polynomial identity is re-proved by exact evaluation on a product grid that is larger than the
degree.  Transcendental input is confined to the three brackets

        157/50 < pi < 63/20,        7067/5000 < sqrt(2),

which are checked here against PI_LO, PI_HI and by squaring.

SU(2) lemma  (s in [0, 1/2]):     sin^2(pi s) >= 16 s^2 (1/2 - s^2).
   piece 1, s in [0, 11/50]:  sin x >= x - x^3/6          (x = pi s)
   piece 2, r = 1/2 - s in [0, 7/25]:  cos y >= 1 - y^2/2  (y = pi r)

SU(3) certificate.  Gaps (g1, g2, t), g1 + g2 + t = 1, Weyl sector t = min gap, d = g1 - g2,
C = cos(pi t), S = sin^2(pi d / 2):
   |Tr W|^2          = (2C - 1)^2 + 8 C S                               (trigonometric identity)
   P - P(Z_3)        = -(5/162) R(t) + (t^2 - 1/3) d^2 + d^4/6          (polynomial identity)
   R(t)              = (1 - 3t)^2 (5 + 30 t - 27 t^2)/5
   (a)  S >= 2 d^2 - d^4                       (SU(2) lemma at s = |d|/2)
   (b)  (2C - 1)^2 >= R(t) on [0, 1/3]         (line lemma; two pieces, split at t = 1/4)
   (c)  (20/81) C (2 - d^2) + t^2 - 1/3 + d^2/6 >= 0 for d^2 <= (1 - 3t)^2, using the chord
        bound C >= 1 - 3t/2                    (bracket lemma)
   =>  (5/162)|Tr W|^2 + P - P(Z_3) >= 0 on the whole Weyl alcove, with equality exactly at the
       Z_3 point (t = 1/3, d = 0) and at the split holonomies (t = 0, d = 0).
"""
from fractions import Fraction as Fr

PI_LO_2 = Fr(157, 50)      # 3.14 < pi   (Mathlib: Real.pi_gt_d2)
PI_HI_2 = Fr(63, 20)       # pi < 3.15   (Mathlib: Real.pi_lt_d2)
SQRT2_LO = Fr(7067, 5000)  # 1.4134 < sqrt 2
KAPPA = Fr(3969, 400)      # = (63/20)^2 >= pi^2


def analytic_certificates():
    from verify_zero_float import (p_add, p_sub, p_mul, p_pow, p_scale, p_eval, certify_positive,
                                   bernstein_coeffs, B4, PI_LO, PI_HI, cos2pi)
    out = {}

    def b4(x):
        return p_eval(B4, x)

    # ---------------------------------------------------------------- transcendental brackets
    out["brackets: 157/50 <= PI_LO < PI_HI <= 63/20 and (7067/5000)^2 < 2"] = (
        PI_LO_2 <= PI_LO < PI_HI <= PI_HI_2 and SQRT2_LO ** 2 < 2)
    out["constants: 9.8596 = (157/50)^2, 9.9225 = (63/20)^2 = kappa, kappa^2 <= 99, 97 <= (157/50)^4"] = (
        PI_LO_2 ** 2 == Fr(98596, 10000) and PI_HI_2 ** 2 == Fr(99225, 10000) == KAPPA
        and KAPPA ** 2 <= 99 and 97 <= PI_LO_2 ** 4)

    # ---------------------------------------------------------------- SU(2) lemma, piece 1
    # P (1 - P s^2/6)^2 = P - P^2 s^2/3 + P^3 s^4/36 >= 9.8596 - 33 s^2  >=  8 - 16 s^2
    q = [Fr(98596, 10000) - 8, Fr(0), Fr(-33) + 16]
    out["SU(2) piece 1: 9.8596 - 33 s^2 - (8 - 16 s^2) > 0 on [0, 11/50] (Bernstein)"] = certify_positive(q, 0, Fr(11, 50))
    out["SU(2) piece 1: x - x^3/6 >= 0, i.e. 1 - kappa s^2/6 > 0 on [0, 11/50]"] = certify_positive(
        [Fr(1), Fr(0), -KAPPA / 6], 0, Fr(11, 50))
    # ---------------------------------------------------------------- SU(2) lemma, piece 2
    # (1 - P r^2/2)^2 - 16 (1/2-r)^2 (1/2 - (1/2-r)^2) = r^2 [(16-P) - 32 r + (16 + P^2/4) r^2]
    ident = True
    for Pn in range(0, 4):
        Pv = Fr(9) + Fr(Pn, 3)
        for rn in range(0, 6):
            r = Fr(rn, 11)
            lhs = (1 - Pv * r * r / 2) ** 2 - 16 * (Fr(1, 2) - r) ** 2 * (Fr(1, 2) - (Fr(1, 2) - r) ** 2)
            rhs = r * r * ((16 - Pv) - 32 * r + (16 + Pv * Pv / 4) * r * r)
            ident &= lhs == rhs
    out["SU(2) piece 2: polynomial identity in (P, r) on a 4 x 6 grid (degrees 2, 4)"] = ident
    q = [16 - KAPPA, Fr(-32), 16 + Fr(97, 4)]
    out["SU(2) piece 2: (16 - kappa) - 32 r + (16 + 97/4) r^2 > 0 on [0, 7/25] (Bernstein)"] = certify_positive(q, 0, Fr(7, 25))
    out["SU(2) piece 2: 1 - kappa r^2/2 > 0 on [0, 7/25]"] = certify_positive([Fr(1), Fr(0), -KAPPA / 2], 0, Fr(7, 25))
    out["SU(2) pieces overlap: [0, 11/50] and s = 1/2 - r, r in [0, 7/25], cover [0, 1/2]"] = (
        Fr(1, 2) - Fr(7, 25) <= Fr(11, 50))

    # ---------------------------------------------------------------- SU(3): polynomial decomposition
    R = p_scale(p_mul(p_pow([Fr(1), Fr(-3)], 2), [Fr(5), Fr(30), Fr(-27)]), Fr(1, 5))
    ident = True
    for tn in range(0, 7):
        for dn in range(-3, 4):
            t = Fr(tn, 18)
            d = Fr(dn, 7)
            g1 = (1 - t + d) / 2
            g2 = (1 - t - d) / 2
            lhs = Fr(2, 3) * (3 * b4(Fr(0)) + 2 * (b4(g1) + b4(g2) + b4(t))) + Fr(1, 405)
            rhs = -Fr(5, 162) * p_eval(R, t) + (t * t - Fr(1, 3)) * d * d + d ** 4 / 6
            ident &= lhs == rhs
    out["SU(3) decomposition: P + 1/405 = -(5/162) R(t) + (t^2 - 1/3) d^2 + d^4/6 on a 7 x 7 grid (degree 4)"] = ident
    out["SU(3) R(t) = (1-3t)^2 (5 + 30 t - 27 t^2)/5 = (5 - 162 t^2 + 432 t^3 - 243 t^4)/5"] = (
        R == [Fr(1), Fr(0), Fr(-162, 5), Fr(432, 5), Fr(-243, 5)])
    # trigonometric identity at the points with rational cosines:  t in {0, 1/3}, d in {0, 1/3, 1/2, 2/3, 1}
    trig = True
    npts = 0
    for (t, d) in ((Fr(0), Fr(0)), (Fr(0), Fr(1, 3)), (Fr(0), Fr(1, 2)), (Fr(0), Fr(2, 3)), (Fr(0), Fr(1)),
                   (Fr(1, 3), Fr(0)), (Fr(1, 3), Fr(1, 3)), (Fr(1, 3), Fr(2, 3))):
        g1 = (1 - t + d) / 2
        g2 = (1 - t - d) / 2
        D = 3 + 2 * (cos2pi(g1) + cos2pi(g2) + cos2pi(t))
        C = cos2pi(t / 2)
        S = (1 - cos2pi(d / 2)) / 2
        trig &= D == (2 * C - 1) ** 2 + 8 * C * S
        npts += 1
    out["SU(3) decomposition: |Tr W|^2 = (2C-1)^2 + 8 C S at 8 rational-cosine points"] = trig and npts == 8

    # ---------------------------------------------------------------- SU(3) line lemma (b)
    # piece 1, t in [0, 1/4]:  2C - 1 >= 1 - kappa t^2 >= 0
    lhs = p_sub(p_pow([Fr(1), Fr(0), -KAPPA], 2), R)
    q1 = [Fr(162, 5) - 2 * KAPPA, Fr(-432, 5), KAPPA ** 2 + Fr(243, 5)]
    out["SU(3) line piece 1: (1 - kappa t^2)^2 - R(t) = t^2 q1(t)  (polynomial identity)"] = (
        lhs == p_mul([Fr(0), Fr(0), Fr(1)], q1))
    out["SU(3) line piece 1: q1(t) > 0 on [0, 1/4] (Bernstein)"] = certify_positive(q1, 0, Fr(1, 4))
    out["SU(3) line piece 1: 1 - kappa t^2 > 0 on [0, 1/4]"] = certify_positive([Fr(1), Fr(0), -KAPPA], 0, Fr(1, 4))
    # piece 2, t in [1/4, 1/3]: chord of cos between pi/4 and pi/3:
    #    C >= (4 - 12 t) sqrt(2)/2 + (12 t - 3)/2  =  1/2 + 6 (sqrt 2 - 1)(1/3 - t)  >=  1/2 + (62/25)(1/3 - t)
    out["SU(3) line piece 2: chord slope 6 (sqrt2 - 1) >= 62/25  (from sqrt2 > 7067/5000)"] = (
        6 * (SQRT2_LO - 1) >= Fr(62, 25))
    q2 = p_sub([Fr(124, 75) ** 2], p_scale([Fr(5), Fr(30), Fr(-27)], Fr(1, 5)))
    out["SU(3) line piece 2: (124/75)^2 - (5 + 30 t - 27 t^2)/5 > 0 on [1/4, 1/3] (Bernstein)"] = certify_positive(
        q2, Fr(1, 4), Fr(1, 3))
    out["SU(3) line: double zeros R(0) = 1 = (2 cos 0 - 1)^2 and R(1/3) = 0 = (2 cos(pi/3) - 1)^2"] = (
        p_eval(R, 0) == 1 and p_eval(R, Fr(1, 3)) == 0)

    # ---------------------------------------------------------------- SU(3) bracket lemma (c)
    # with C >= 1 - 3t/2 (chord of cos on [0, pi/3]) and D = d^2 in [0, (1-3t)^2]:
    #    (20/81)(1 - 3t/2)(2 - D) + t^2 - 1/3 + D/6 = G0(t) + D * k(t),  k(t) = 10 t/27 - 13/162
    G0 = [Fr(13, 81), Fr(-60, 81), Fr(1)]
    kt = [Fr(-13, 162), Fr(10, 27)]
    ident = True
    for tn in range(0, 4):
        for Dn in range(0, 3):
            t = Fr(tn, 9)
            D = Fr(Dn, 2)
            ident &= (Fr(20, 81) * (1 - Fr(3, 2) * t) * (2 - D) + t * t - Fr(1, 3) + D / 6
                      == p_eval(G0, t) + D * p_eval(kt, t))
    out["SU(3) bracket: affine-in-D identity on a 4 x 3 grid (degrees 2, 1)"] = ident
    out["SU(3) bracket: G0(t) = 13/81 - 60 t/81 + t^2 > 0 on [0, 1/3] (Bernstein)"] = certify_positive(G0, 0, Fr(1, 3))
    G1 = p_add(G0, p_mul(p_pow([Fr(1), Fr(-3)], 2), kt))
    out["SU(3) bracket: G0 + (1-3t)^2 k = 13/162 + t/9 - 35 t^2/18 + 10 t^3/3"] = (
        G1 == [Fr(13, 162), Fr(1, 9), Fr(-35, 18), Fr(10, 3)])
    out["SU(3) bracket: G0 + (1-3t)^2 k > 0 on [0, 1/3] (Bernstein, endpoint D = (1-3t)^2)"] = certify_positive(
        G1, 0, Fr(1, 3))
    out["SU(3) bracket: 2 - D > 0 on the sector, i.e. 2 - (1-3t)^2 > 0 on [0, 1/3] (Bernstein)"] = certify_positive(
        p_sub([Fr(2)], p_pow([Fr(1), Fr(-3)], 2)), 0, Fr(1, 3))
    # Bernstein coefficients are reported for the record (all strictly positive):
    out["SU(3) bracket: raw Bernstein coefficients of G0 + (1-3t)^2 k on [0, 13/60] all > 0"] = (
        min(bernstein_coeffs(G1, 0, Fr(13, 60))) > 0)

    # ---------------------------------------------------------------- equality cases and sharpness
    # value of F = (5/162) D + P + 1/405 at the two types of zero, through the decomposition
    def F_dec(t, d, C, S):
        return (Fr(5, 162) * ((2 * C - 1) ** 2 + 8 * C * S) - Fr(5, 162) * p_eval(R, t)
                + (t * t - Fr(1, 3)) * d * d + d ** 4 / 6)
    out["SU(3) equality cases: F = 0 at (t, d) = (1/3, 0) [Z_3] and (0, 0) [split]"] = (
        F_dec(Fr(1, 3), Fr(0), Fr(1, 2), Fr(0)) == 0 and F_dec(Fr(0), Fr(0), Fr(1), Fr(0)) == 0)
    out["SU(3) sector corner (t, d) = (0, 1) [centre element]: F = 9*5/162 - 16/81 > 0"] = (
        F_dec(Fr(0), Fr(1), Fr(1), Fr(1)) == Fr(5, 162) * 9 - Fr(16, 81) > 0)
    return out


if __name__ == "__main__":
    res = analytic_certificates()
    for k, v in res.items():
        print(("PASS " if v else "FAIL ") + k)
    raise SystemExit(0 if all(res.values()) else 1)
