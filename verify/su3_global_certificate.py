#!/usr/bin/env python3
"""
su3_global_certificate.py -- rigorous ZERO-FLOAT computer-assisted proof that, for SU(3),

    eta * |Tr W|^2  +  P(W)  -  P(W_0)  >=  0     for all W in SU(3),  at eta = eta* = 5/162,

where P = L^4 V_GPY / pi^2 = (2/3) sum_{ij} B4({x_i - x_j}) and W_0 is the Z_3-symmetric holonomy.
Equality holds exactly at W_0 and at the three "split" holonomies (Z_3 images of diag(1,-1,-1)).

Consequently (Theorem 5.1 of the paper): with Delta V = (c_1/(pi^2 L^4)) |Tr W|^2,
the Z_3 point is the UNIQUE strict global minimum of V_GPY + Delta V  iff  c_1 > 5 pi^4 / 162.

Method (all arithmetic in Q, outward-rounded to dyadics; pi enclosed by Machin series):
  * Weyl alcove T = {(a,b): a,b >= 0, a+b <= 1}, a = x1-x2, b = x2-x3  (gaps a, b, 1-a-b).
    On T every pairwise difference lies in [0,1], so P is ONE polynomial and F is C^infty on T.
  * Zero patches Q_i (boxes of half-width rho around the 4 zeros): F(q0)=0, grad F(q0)=0 exactly,
    and the interval Hessian over Q_i is positive definite  =>  F > 0 on (T cap Q_i) minus {q0}
    (Taylor with Lagrange remainder along the segment, T cap Q_i convex).
  * Elsewhere: branch & bound with the mean-value form  F(B) >= F(mid) - sum_i |dF_i(B)| * h_i > 0.
"""
from fractions import Fraction as Fr
import sys

DY = 2 ** 80           # dyadic resolution for outward rounding


def rdown(x):
    x = Fr(x)
    return Fr((x.numerator * DY) // x.denominator, DY)


def rup(x):
    x = Fr(x)
    return Fr(-((-x.numerator * DY) // x.denominator), DY)


class I:
    """closed rational interval [lo, hi] with outward dyadic rounding"""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        self.lo, self.hi = Fr(lo), Fr(hi)
        assert self.lo <= self.hi

    @staticmethod
    def _c(o):
        return o if isinstance(o, I) else I(o)

    def __add__(self, o):
        o = I._c(o)
        return I(rdown(self.lo + o.lo), rup(self.hi + o.hi))
    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + (-I._c(o))

    def __rsub__(self, o):
        return I._c(o) - self

    def __mul__(self, o):
        o = I._c(o)
        ps = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return I(rdown(min(ps)), rup(max(ps)))
    __rmul__ = __mul__

    def pow(self, n):
        if n == 0:
            return I(1)
        if n % 2 == 0 and self.lo <= 0 <= self.hi:
            m = max(-self.lo, self.hi)
            return I(0, rup(m ** n))
        vals = [self.lo ** n, self.hi ** n]
        return I(rdown(min(vals)), rup(max(vals)))

    def mag(self):
        return max(abs(self.lo), abs(self.hi))

    def __repr__(self):
        return "[%s, %s]" % (self.lo, self.hi)


# ---------------------------------------------------------------- pi enclosure (Machin)
def atan_inv_bracket(n, terms):
    """arctan(1/n) as alternating series; partial sums S_{2m} > atan > S_{2m+1}"""
    s = Fr(0)
    sums = []
    for k in range(terms):
        s += Fr((-1) ** k, (2 * k + 1) * n ** (2 * k + 1))
        sums.append(s)
    lo = min(sums[-1], sums[-2])
    hi = max(sums[-1], sums[-2])
    return lo, hi


def pi_interval(terms=40):
    a_lo, a_hi = atan_inv_bracket(5, terms)
    b_lo, b_hi = atan_inv_bracket(239, terms)
    return I(rdown(16 * a_lo - 4 * b_hi), rup(16 * a_hi - 4 * b_lo))


PI = pi_interval()


def fact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


# ---------------------------------------------------------------- trig on intervals
NT = 19  # Taylor terms (|X| <= 3.3: remainder < 1e-25)


def _cos_core(X):
    """cos on interval X with |X| <= ~3.3 : Taylor + Lagrange remainder"""
    s = I(0)
    for j in range(NT):
        s = s + X.pow(2 * j) * Fr((-1) ** j, fact(2 * j))
    R = X.mag() ** (2 * NT) / fact(2 * NT)
    return I(rdown(max(s.lo - R, Fr(-1))), rup(min(s.hi + R, Fr(1))))


def _sin_core(X):
    s = I(0)
    for j in range(NT):
        s = s + X.pow(2 * j + 1) * Fr((-1) ** j, fact(2 * j + 1))
    R = X.mag() ** (2 * NT + 1) / fact(2 * NT + 1)
    return I(rdown(max(s.lo - R, Fr(-1))), rup(min(s.hi + R, Fr(1))))


def _reduce(Y):
    """Y: interval of turns y; returns 2 pi (y - k) with k = nearest integer to midpoint"""
    mid = (Y.lo + Y.hi) / 2
    k = (mid + Fr(1, 2)).__floor__()
    return (Y - k) * PI * 2


def _mid_rad(X):
    m = (X.lo + X.hi) / 2
    r = (X.hi - X.lo) / 2
    return I(m), r


def cos2pi(Y):
    """2nd-order Taylor form about the midpoint m of X = 2 pi (Y - k):
       cos(X) in cos(m) - sin(m) [-r, r] + [-r^2/2, r^2/2]   (|cos''| <= 1)"""
    M, r = _mid_rad(_reduce(Y))
    if r == 0:
        return _cos_core(M)
    return _cos_core(M) - _sin_core(M) * I(-r, r) + I(-r * r / 2, r * r / 2)


def sin2pi(Y):
    M, r = _mid_rad(_reduce(Y))
    if r == 0:
        return _sin_core(M)
    return _sin_core(M) + _cos_core(M) * I(-r, r) + I(-r * r / 2, r * r / 2)


# ---------------------------------------------------------------- the SU(3) function
def B4(x):
    return x.pow(4) - 2 * x.pow(3) + x.pow(2) - Fr(1, 30)


def B4p(x):
    return 4 * x.pow(3) - 6 * x.pow(2) + 2 * x


def B2(x):
    return x.pow(2) - x + Fr(1, 6)


P0 = Fr(-1, 405)          # P at the Z_3 point  (= -1/(45 N^2))


def F(a, b, eta):
    """F = eta |Tr W|^2 + P - P0 on intervals a, b (gaps)"""
    s = a + b
    D = 3 + 2 * (cos2pi(a) + cos2pi(b) + cos2pi(s))
    P = Fr(2, 3) * (3 * Fr(-1, 30)) + Fr(4, 3) * (B4(a) + B4(b) + B4(s))
    return eta * D + P - P0


def gradF(a, b, eta):
    s = a + b
    ss = sin2pi(s)
    Fa = -4 * PI * eta * (sin2pi(a) + ss) + Fr(4, 3) * (B4p(a) + B4p(s))
    Fb = -4 * PI * eta * (sin2pi(b) + ss) + Fr(4, 3) * (B4p(b) + B4p(s))
    return Fa, Fb


def hessF(a, b, eta):
    s = a + b
    cs = cos2pi(s)
    k = -8 * PI * PI * eta
    Faa = k * (cos2pi(a) + cs) + 16 * (B2(a) + B2(s))
    Fbb = k * (cos2pi(b) + cs) + 16 * (B2(b) + B2(s))
    Fab = k * cs + 16 * B2(s)
    return Faa, Fbb, Fab


def hess_pd(a, b, eta):
    Faa, Fbb, Fab = hessF(a, b, eta)
    if Faa.lo <= 0 or Fbb.lo <= 0:
        return False
    det_lo = Faa.lo * Fbb.lo - Fab.mag() ** 2
    return det_lo > 0


ETA_STAR = Fr(5, 162)
ZEROS = [(Fr(1, 3), Fr(1, 3)), (Fr(0), Fr(1, 2)), (Fr(1, 2), Fr(0)), (Fr(1, 2), Fr(1, 2))]


def exact_zero_checks(eta=ETA_STAR):
    """F(q0) = 0 and grad F(q0) = 0 at the 4 zeros, using EXACT values
       (cos at multiples of 1/3, 1/2 turn rational; sin(2pi/3) + sin(4pi/3) = 0, sin(0)=sin(pi)=0)."""
    from verify_zero_float import cos2pi as cq, p_eval, B4 as B4poly, p_der
    B4d = p_der(B4poly)
    out = []
    for (a, b) in ZEROS:
        s = a + b
        D = 3 + 2 * (cq(a) + cq(b) + cq(s))
        P = Fr(2, 3) * (3 * Fr(-1, 30)) + Fr(4, 3) * (p_eval(B4poly, a) + p_eval(B4poly, b) + p_eval(B4poly, s))
        val = eta * D + P - P0
        # sin parts: sin(2 pi a) + sin(2 pi s) and sin(2 pi b) + sin(2 pi s) vanish exactly:
        # for the split points all arguments are in {0, 1/2, 1} turns; at the center a=b=1/3, s=2/3
        # and sin(2pi/3) = -sin(4pi/3).
        args_ok = all(2 * t in (0, 1, 2) for t in (a, b, s)) or (a, b, s) == (Fr(1, 3), Fr(1, 3), Fr(2, 3))
        Ba = p_eval(B4d, a) + p_eval(B4d, s)
        Bb = p_eval(B4d, b) + p_eval(B4d, s)
        out.append((val == 0, args_ok, Ba == 0, Bb == 0))
    return out


def certify(eta=ETA_STAR, rho=Fr(1, 1024), max_boxes=400000, verbose=False):
    stats = {"boxes": 0, "accepted": 0, "patch_skip": 0, "outside": 0}
    # 1) patch lemmas
    patches = []
    for (a0, b0) in ZEROS:
        A = I(a0 - rho, a0 + rho)
        Bv = I(b0 - rho, b0 + rho)
        if not hess_pd(A, Bv, eta):
            return False, stats, "patch Hessian not PD at %s" % ((a0, b0),)
        patches.append((a0 - rho, a0 + rho, b0 - rho, b0 + rho))

    def in_patch(a1, a2, b1, b2):
        return any(p[0] <= a1 and a2 <= p[1] and p[2] <= b1 and b2 <= p[3] for p in patches)

    stack = [(Fr(0), Fr(1), Fr(0), Fr(1))]
    while stack:
        a1, a2, b1, b2 = stack.pop()
        stats["boxes"] += 1
        if stats["boxes"] > max_boxes:
            return False, stats, "box budget exceeded"
        if a1 + b1 > 1:
            stats["outside"] += 1
            continue
        if in_patch(a1, a2, b1, b2):
            stats["patch_skip"] += 1
            continue
        am, bm = (a1 + a2) / 2, (b1 + b2) / 2
        ha, hb = (a2 - a1) / 2, (b2 - b1) / 2
        Fm = F(I(am), I(bm), eta)
        A, Bx = I(a1, a2), I(b1, b2)
        # first-order mean-value form
        ga, gb = gradF(A, Bx, eta)
        lb = Fm.lo - ga.mag() * ha - gb.mag() * hb
        if lb <= 0:
            # second-order Taylor form about the midpoint (Lagrange remainder with box Hessian)
            ga0, gb0 = gradF(I(am), I(bm), eta)
            Haa, Hbb, Hab = hessF(A, Bx, eta)
            lb2 = (Fm.lo - ga0.mag() * ha - gb0.mag() * hb
                   - (Haa.mag() * ha * ha + 2 * Hab.mag() * ha * hb + Hbb.mag() * hb * hb) / 2)
            lb = max(lb, lb2)
        if lb > 0:
            stats["accepted"] += 1
            continue
        if Fm.hi < 0 and a1 + b2 <= 1 and a2 + b1 <= 1 and am + bm <= 1:
            return False, stats, "F negative at %s" % ((am, bm),)
        if a2 - a1 < Fr(1, 2 ** 30):
            return False, stats, "resolution exhausted near %s" % ((am, bm),)
        stack += [(a1, am, b1, bm), (am, a2, b1, bm), (a1, am, bm, b2), (am, a2, bm, b2)]
    return True, stats, "ok"


def certify_negative_below(eta):
    """for eta < 5/162 the split point beats the Z_3 point: F(split) = eta - 5/162 < 0 (exact)"""
    return eta * 1 + (Fr(-5, 162)) < 0


if __name__ == "__main__":
    print("pi enclosure inside (3.14159265358979323846, ...847):", Fr(314159265358979323846, 10 ** 20) < PI.lo and PI.hi < Fr(314159265358979323847, 10 ** 20), "width", PI.hi - PI.lo < Fr(1, 10 ** 20))
    print("exact zero checks:", exact_zero_checks())
    ok, st, msg = certify(verbose=True)
    print("SU(3) global certificate at eta*=5/162:", ok, st, msg)
    sys.exit(0 if ok else 1)
