"""Balanced half-square identity and the general second-order bound (exact rational arithmetic).

xi-units as in PROOF_ASYMPTOTIC.md: terms xi in [0, a], r = mu/a + (1-1/a) q,
RR(w) = int_0^w r(x) r(w-x) dx, BB the same with 1-r, Q(w) = int_0^w r, P = 2Q - w.
Coupled sums w <= 1 have colour mu(a w); free sums w > 1 get the optimal colour (cost min(RR, BB)).

Checks
  [1] J = E_a(r) + W_coupled            (E_a = int_0^a min(RR,BB), W = int_0^1 mu P_+ + nu P_-)
  [2] balanced half-square identity for Y = a/2 and Q(2c) = c:
        Dh = Lin_c + 2cG + G^2 - int_0^{2c} P_- - int_{2c}^Y P_+ - int_0^Y (K-P)_+
  [3] the general second-order bound  J >= c^2/(a(2a+1)) + H_geom(c)
"""
from fractions import Fraction as Fr
import random
import sys


# ---------- step functions: list of (x0, x1, v), sorted, covering [0, L] ----------

def normalize(pcs):
    out = []
    for x0, x1, v in pcs:
        if x1 <= x0:
            continue
        if out and out[-1][2] == v and out[-1][1] == x0:
            out[-1] = (out[-1][0], x1, v)
        else:
            out.append((x0, x1, v))
    return out


def from_breaks(L, segs, default):
    """segs: list of (x0, x1, v) overriding a constant default on [0, L] (later segs win)."""
    pts = {Fr(0), Fr(L)}
    for x0, x1, _ in segs:
        pts.add(max(Fr(0), min(Fr(L), x0)))
        pts.add(max(Fr(0), min(Fr(L), x1)))
    pts = sorted(pts)
    out = []
    for p, q in zip(pts, pts[1:]):
        m = (p + q) / 2
        v = default
        for x0, x1, w in segs:
            if x0 <= m < x1:
                v = w
        out.append((p, q, Fr(v)))
    return normalize(out)


def value(pcs, x):
    for x0, x1, v in pcs:
        if x0 <= x < x1:
            return v
    return pcs[-1][2]


def combine(f_pcs, g_pcs, op):
    pts = sorted({p for p, _, _ in f_pcs} | {q for _, q, _ in f_pcs} | {p for p, _, _ in g_pcs} | {q for _, q, _ in g_pcs})
    out = []
    for p, q in zip(pts, pts[1:]):
        m = (p + q) / 2
        out.append((p, q, op(value(f_pcs, m), value(g_pcs, m))))
    return normalize(out)


def restrict(pcs, L):
    return normalize([(x0, min(x1, L), v) for x0, x1, v in pcs if x0 < L])


# ---------- piecewise linear functions: sorted knots [(x, y)] ----------

def cumulative(pcs):
    knots = [(pcs[0][0], Fr(0))]
    s = Fr(0)
    for x0, x1, v in pcs:
        s += v * (x1 - x0)
        knots.append((x1, s))
    return knots


def pl_eval(knots, x):
    """piecewise linear, constant extension outside the knot range"""
    if x <= knots[0][0]:
        return knots[0][1]
    if x >= knots[-1][0]:
        return knots[-1][1]
    lo, hi = 0, len(knots) - 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if knots[mid][0] <= x:
            lo = mid
        else:
            hi = mid
    (x0, y0), (x1, y1) = knots[lo], knots[hi]
    return y0 + (y1 - y0) * (x - x0) / (x1 - x0)


def conv_fn(f_pcs, g_pcs):
    """returns (knot set, evaluator) for (f*g)(w) = int f(x) g(w-x) dx, f, g supported on their ranges"""
    Fk = cumulative(f_pcs)
    knots = set()
    for p, q, _ in f_pcs:
        for c, d, _ in g_pcs:
            knots.update((p + c, p + d, q + c, q + d))

    def ev(w):
        return sum(v * (pl_eval(Fk, w - c) - pl_eval(Fk, w - d)) for c, d, v in g_pcs)
    return knots, ev


def integrate_linear_pieces(knots, fn, lo, hi, kind):
    """exact integral over [lo, hi] of fn (linear between consecutive knots); kind in
    'id', 'pos', 'neg' (positive / negative part)"""
    pts = sorted({k for k in knots if lo < k < hi} | {lo, hi})
    tot = Fr(0)
    for p, q in zip(pts, pts[1:]):
        yp, yq = fn(p), fn(q)
        if kind == 'id':
            tot += (q - p) * (yp + yq) / 2
            continue
        sgn = 1 if kind == 'pos' else -1
        yp, yq = sgn * yp, sgn * yq
        if yp >= 0 and yq >= 0:
            tot += (q - p) * (yp + yq) / 2
        elif yp > 0 > yq:
            z = p + (q - p) * yp / (yp - yq)
            tot += (z - p) * yp / 2
        elif yq > 0 > yp:
            z = p + (q - p) * (-yp) / (yq - yp)
            tot += (q - z) * yq / 2
    return tot


# ---------- the model ----------

class Colouring:
    def __init__(self, a, mu, q):
        self.a = Fr(a)
        a = self.a
        self.mu = mu
        self.q = q
        self.r = combine(mu, q, lambda m, qq: m / a + (1 - 1 / a) * qq)
        self.b = [(x0, x1, 1 - v) for x0, x1, v in self.r]
        self.RRk, self.RR = conv_fn(self.r, self.r)
        self.BBk, self.BB = conv_fn(self.b, self.b)
        self.Qk = cumulative(self.r)
        self.knots = self.RRk | self.BBk | {x for x, _ in self.Qk}
        # z-colour of coupled sums: mu(a w)
        self.zk = {x0 / a for x0, _, _ in mu} | {x1 / a for _, x1, _ in mu}

    def Q(self, w):
        return pl_eval(self.Qk, w)

    def P(self, w):
        return 2 * self.Q(w) - w

    def J(self):
        a = self.a
        tot = Fr(0)
        # coupled: split at z-colour breakpoints
        pts = sorted({k for k in self.knots | self.zk if 0 < k < 1} | {Fr(0), Fr(1)})
        for p, q in zip(pts, pts[1:]):
            c = value(self.mu, a * (p + q) / 2)
            f = lambda w: c * self.RR(w) + (1 - c) * self.BB(w)
            tot += (q - p) * (f(p) + f(q)) / 2
        # free: optimal colour
        tot += self.minRRBB(Fr(1), a)
        return tot

    def minRRBB(self, lo, hi):
        d = lambda w: self.RR(w) - self.BB(w)
        return integrate_linear_pieces(self.knots, self.BB, lo, hi, 'id') - \
            integrate_linear_pieces(self.knots, d, lo, hi, 'neg')

    def W_coupled(self):
        a = self.a
        pts = sorted({k for k in {x for x, _ in self.Qk} | self.zk if 0 < k < 1} | {Fr(0), Fr(1)})
        tot = Fr(0)
        for p, q in zip(pts, pts[1:]):
            m = value(self.mu, a * (p + q) / 2)
            tot += m * integrate_linear_pieces({p, q}, self.P, p, q, 'pos')
            tot += (1 - m) * integrate_linear_pieces({p, q}, self.P, p, q, 'neg')
        return tot

    def balanced_c(self, guess=Fr(1, 2)):
        """root of g(c) = Q(2c) - c nearest to guess (g is piecewise linear)"""
        g = lambda c: self.Q(2 * c) - c
        ks = sorted({x / 2 for x, _ in self.Qk} | {Fr(0)})
        best = None
        for p, q in zip(ks, ks[1:]):
            gp, gq = g(p), g(q)
            if gp == 0:
                cand = p
            elif (gp > 0) != (gq > 0) and gq != gp:
                cand = p + (q - p) * gp / (gp - gq)
            else:
                continue
            if cand > 0 and (best is None or abs(cand - guess) < abs(best - guess)):
                best = cand
        return best


def half_square(col, Y):
    """Dh = int_0^Y min(RR,BB) + int_Y^{2Y} min(RRh, BBh), pairs restricted to [0, Y]^2"""
    rY = restrict(col.r, Y)
    bY = [(x0, x1, 1 - v) for x0, x1, v in rY]
    k1, RRh = conv_fn(rY, rY)
    k2, BBh = conv_fn(bY, bY)
    kn = k1 | k2
    d = lambda w: RRh(w) - BBh(w)
    part2 = integrate_linear_pieces(kn, BBh, Y, 2 * Y, 'id') - integrate_linear_pieces(kn, d, Y, 2 * Y, 'neg')
    return col.minRRBB(Fr(0), Y) + part2


def identity_terms(col, c, Y):
    a = col.a
    r = col.r
    lin = Fr(0)
    for x0, x1, v in r:
        lo, hi = max(x0, Fr(0)), min(x1, c)
        if lo < hi:   # 2 int (1-r)(c-s)
            lin += 2 * (1 - v) * ((c - lo) ** 2 - (c - hi) ** 2) / 2
        lo, hi = max(x0, c), min(x1, 2 * c)
        if lo < hi:   # 2 int r (s-c)
            lin += 2 * v * ((hi - c) ** 2 - (lo - c) ** 2) / 2
    G = col.Q(Y) - c
    Pk = {x for x, _ in col.Qk}
    Pm = integrate_linear_pieces(Pk, col.P, Fr(0), 2 * c, 'neg')
    Pp = integrate_linear_pieces(Pk, col.P, 2 * c, Y, 'pos')
    K = col.P(Y)
    KmP = lambda t: K - col.P(t)
    KP = integrate_linear_pieces(Pk, KmP, Fr(0), Y, 'pos')
    return lin, G, Pm, Pp, KP


def H_geom(a, c):
    """int_{2c}^1 min((1-2/a)(w-2c), 2(1-1/a) min(c, a(1-w)))_+ dw  (0 if c >= 1/2)"""
    a = Fr(a)
    if 2 * c >= 1:
        return Fr(0)
    bz = lambda w: (1 - 2 / a) * (w - 2 * c)
    rz = lambda w: 2 * (1 - 1 / a) * min(c, a * (1 - w))
    f = lambda w: max(Fr(0), min(bz(w), rz(w)))
    # knots: 2c, 1 - c/a, crossing of bz and the sloped part of rz, 1
    w1 = 1 - c / a
    # bz(w) = 2(1-1/a) a (1-w)  ->  w = (2(a-1) + (1-2/a) 2c) / (2(a-1) + (1-2/a))
    wx = (2 * (a - 1) + (1 - 2 / a) * 2 * c) / (2 * (a - 1) + (1 - 2 / a))
    pts = sorted({p for p in (2 * c, w1, wx, Fr(1)) if 2 * c <= p <= 1})
    return sum((q - p) * (f(p) + f(q)) / 2 for p, q in zip(pts, pts[1:]))


# ---------- test colourings ----------

def gstar(a):
    a = Fr(a)
    D = 8 * a ** 3 + 4 * a ** 2 - 2 * a + 1
    t1, B, t3 = 4 * a ** 3 / D, (4 * a ** 3 + 2 * a ** 2) / D, a * (D - 1) / D
    mu = from_breaks(a, [(Fr(0), t1, 1), (t3, a, 1)], 0)
    q = from_breaks(a, [(Fr(0), B, 1)], 0)
    return mu, q, (t1, B, t3)


def rnd(rng, lo, hi, den):
    lo, hi = Fr(lo), Fr(hi)
    return lo + (hi - lo) * Fr(rng.randrange(den + 1), den)


def perturbed(a, rng, kind):
    a = Fr(a)
    mu0, q0, (t1, B, t3) = gstar(a)
    den = 997
    mus = [(Fr(0), t1 + rnd(rng, -1, 1, den) / (8 * a), 1), (t3 + rnd(rng, -1, 1, den) / (64 * a * a), a, 1)]
    Bq = B + rnd(rng, -1, 1, den) / (16 * a * a)
    qs = [(Fr(0), Bq, 1)]
    if kind in ('blur', 'mix'):
        w = rnd(rng, 0, 1, den) / (4 * a) * Fr(rng.choice([1, 1, 4, 16]))
        qs.append((Bq - w, Bq + w, rnd(rng, 0, 1, 8)))
    if kind in ('defects', 'mix'):
        for _ in range(rng.randrange(1, 5)):
            x = rnd(rng, 0, 3, den)
            L = rnd(rng, 0, 1, den) / (16 * a)
            qs.append((x, x + L, rnd(rng, 0, 1, 4)))
    if kind in ('mudef', 'mix'):
        for _ in range(rng.randrange(1, 5)):
            x = rnd(rng, 0, 2, den) if rng.random() < 0.7 else rnd(rng, a - 2, a, den)
            L = rnd(rng, 0, 1, den) / (4 * a)
            mus.append((x, x + L, rnd(rng, 0, 1, 4)))
    if kind == 'shiftc':   # threshold well below 1/2 (H regime)
        d = rnd(rng, 0, 1, den) / (2 * a)
        qs = [(Fr(0), Fr(1, 2) - d, 1)]
        mus = [(Fr(0), Fr(1, 2) - d - rnd(rng, 0, 1, den) / (2 * a), 1),
               (a - rnd(rng, 0, 1, den) * 2 * a * d, a, 1)]
    mu = from_breaks(a, mus, 0)
    q = from_breaks(a, qs, 0)
    return mu, q


def adversarial(a, rng):
    a = Fr(a)
    mu0, q0, (t1, B, t3) = gstar(a)
    den = 4093
    kind = rng.choice(['nearc', 'far', 'zero', 'mu2c', 'qfar', 'blurmix', 'frac', 'tiny'])
    c0 = Fr(1, 2) + rnd(rng, -1, 1, den) / (2 * a * a) * rng.choice([1, 4, 16, 64])
    mus = [(Fr(0), c0 - rnd(rng, 0, 1, den) / (2 * a), 1)]
    if rng.random() < 0.7:
        mus.append((a - rnd(rng, 0, 1, den) / (4 * a * a) * rng.choice([1, 8, 64]), a, 1))
    qs = [(Fr(0), c0, 1)]
    if kind == 'nearc':   # dense defects of both colours within ~1/a of c
        for _ in range(rng.randrange(1, 6)):
            x = c0 + rnd(rng, -1, 1, den) / a
            L = rnd(rng, 0, 1, den) / (4 * a)
            qs.append((x, x + L, rnd(rng, 0, 1, 4)))
    elif kind == 'far':   # defects far from c in [0, 2c]
        for _ in range(rng.randrange(1, 6)):
            x = rnd(rng, 0, 1, den)
            L = rnd(rng, 0, 1, den) / (8 * a)
            qs.append((x, x + L, rnd(rng, 0, 1, 4)))
    elif kind == 'zero':  # blue defects near 0
        for _ in range(rng.randrange(1, 4)):
            x = rnd(rng, 0, 1, den) / a
            L = rnd(rng, 0, 1, den) / (8 * a)
            qs.append((x, x + L, rnd(rng, 0, 1, 2)))
    elif kind == 'mu2c':  # red multiples in (c, 2c] and blue multiples near 0
        for _ in range(rng.randrange(1, 5)):
            x = rnd(rng, 0, 1, den) * 2
            L = rnd(rng, 0, 1, den) / 4
            mus.append((x, x + L, rnd(rng, 0, 1, 2)))
    elif kind == 'qfar':  # red q mass beyond 2c, incl. (a/2, a]
        for _ in range(rng.randrange(1, 4)):
            x = rnd(rng, 1, a, den)
            L = rnd(rng, 0, 1, den) / (8 * a)
            qs.append((x, x + L, rnd(rng, 0, 1, 2)))
    elif kind == 'blurmix':
        w = rnd(rng, 0, 1, den) / (a * a) * rng.choice([1, 4, 16, 64])
        qs.append((c0 - w, c0 + w, rnd(rng, 0, 1, 16)))
        for _ in range(rng.randrange(0, 3)):
            x = c0 - rnd(rng, 0, 1, den) / (2 * a)
            mus.append((x, x + rnd(rng, 0, 1, den) / (8 * a), rnd(rng, 0, 1, 2)))
    elif kind == 'frac':  # fractional colours everywhere near the structure
        for _ in range(rng.randrange(2, 7)):
            x = rnd(rng, 0, 2, den)
            L = rnd(rng, 0, 1, den) / (2 * a)
            if rng.random() < 0.5:
                qs.append((x, x + L, rnd(rng, 0, 1, 16)))
            else:
                mus.append((x, x + L, rnd(rng, 0, 1, 16)))
    elif kind == 'tiny':  # tiny-scale perturbations around g*
        mus = [(Fr(0), t1 + rnd(rng, -1, 1, den) / (8 * a * a), 1), (t3 + rnd(rng, -1, 1, den) / (8 * a ** 3), a, 1)]
        qs = [(Fr(0), B + rnd(rng, -1, 1, den) / (8 * a ** 3), 1)]
        for _ in range(rng.randrange(0, 3)):
            x = B + rnd(rng, -1, 1, den) / (a * a)
            qs.append((x, x + rnd(rng, 0, 1, den) / (8 * a ** 3), rnd(rng, 0, 1, 4)))
    return kind, from_breaks(a, mus, 0), from_breaks(a, qs, 0)


def mass(pcs, lo, hi, fn=lambda v: v):
    t = Fr(0)
    for x0, x1, v in pcs:
        l, h = max(x0, lo), min(x1, hi)
        if l < h:
            t += fn(v) * (h - l)
    return t

def chain(a, mu, q):
    A = Fr(a); a = A
    col = Colouring(a, mu, q)
    J = col.J()
    c = col.balanced_c()
    if c is None: return None
    Y = a / 2
    # pieces of the exact splitting
    E = col.minRRBB(Fr(0), a)
    # W_tiny and W_H
    def Wpart(lo, hi, which):
        pts = sorted({k for k in {x for x, _ in col.Qk} | col.zk if lo < k < hi} | {lo, hi})
        tot = Fr(0)
        for p, qq in zip(pts, pts[1:]):
            m = value(col.mu, a * (p + qq) / 2)
            if which == 'pos': tot += m * integrate_linear_pieces({p, qq}, col.P, p, qq, 'pos')
            else: tot += (1 - m) * integrate_linear_pieces({p, qq}, col.P, p, qq, 'neg')
        return tot
    Wt = Wpart(Fr(0), c / a, 'pos')
    WH = Wpart(2 * c, Fr(1), 'neg') if 2 * c < 1 else Fr(0)
    Dh = half_square(col, Y)
    # Ext = int_Y^{2Y} min(RR_ext, BB_ext), RR_ext = RR - RRh
    rY = restrict(col.r, Y); bY = [(x0, x1, 1 - v) for x0, x1, v in rY]
    k1, RRh = conv_fn(rY, rY); k2, BBh = conv_fn(bY, bY)
    kn = col.knots | k1 | k2
    RRe = lambda w: col.RR(w) - RRh(w); BBe = lambda w: col.BB(w) - BBh(w)
    Ext = integrate_linear_pieces(kn, BBe, Y, 2 * Y, 'id') - integrate_linear_pieces(kn, lambda w: RRe(w) - BBe(w), Y, 2 * Y, 'neg')
    ok_a = J >= Dh + Ext + Wt + WH
    # error terms
    nu = [(x0, x1, 1 - v) for x0, x1, v in mu]
    N = lambda x: mass(nu, Fr(0), x)
    Bq = lambda x: (1 - 1 / a) * mass(q, Fr(0), x, lambda v: 1 - v)
    beta = lambda x: mass(col.r, Fr(0), x, lambda v: 1 - v)
    rho = lambda t: mass(col.r, t, 2 * c)
    T = min(c, 2 * beta(c))
    # E1
    E1 = Fr(0)
    for x0, x1, v in mu:
        pass
    # exact E1 = (2/a) int_0^c mu(t) beta(t/a) dt: integrate piecewise (beta(t/a) piecewise linear in t)
    br = cumulative([(x0, x1, 1 - v) for x0, x1, v in col.r])
    pts = sorted({x0 for x0, _, _ in mu} | {x1 for _, x1, _ in mu} | {a * x for x, _ in br} | {Fr(0), c})
    pts = [p for p in pts if 0 <= p <= c]
    for p, qq in zip(pts, pts[1:]):
        m = value(mu, (p + qq) / 2)
        E1 += 2 / a * m * (qq - p) * (pl_eval(br, p / a) + pl_eval(br, qq / a)) / 2
    Pk = {x for x, _ in col.Qk}
    E2 = integrate_linear_pieces(Pk, col.P, Fr(0), c, 'neg')
    E3 = integrate_linear_pieces(Pk, col.P, c, 2 * c, 'neg')
    E4 = integrate_linear_pieces(Pk, col.P, 2 * c, Y, 'pos')
    K = col.P(Y)
    E5 = integrate_linear_pieces(Pk, lambda t: K - col.P(t), Fr(0), Y, 'pos')
    Gq = (1 - 1 / a) * mass(q, 2 * c, Y)
    checks = {
        'E1': E1 <= 2 * c / a * beta(c / a),
        'E2': E2 <= 2 * T * beta(T),
        'E3': E3 <= 2 * T * rho(2 * c - T),
        'E4': E4 <= 2 * Gq ** 2 / (1 - 2 / a),
        'E5': E5 <= 2 * Gq ** 2 / (1 - 2 / a),
    }
    # (c) H part
    if 2 * c < 1:
        d = Fr(1, 2) - c
        checks['H'] = WH + Ext >= H_geom(a, c) - 4 * d * Gq - c / a * Bq(c / 2)
    # (d) Phi0
    tstar = 2 * a * c / (2 * a + 1)
    Phi0 = Fr(0)
    for x0, x1, v in mu:
        l, h = x0, min(x1, c)
        if l < h:
            Phi0 += v * (h * h - l * l) / 2 / a ** 2 + 2 / a * (1 - v) * ((c - l) ** 2 - (c - h) ** 2) / 2
    T1 = max(T, c / a)
    checks['Phi0'] = Phi0 - 2 * c / a ** 2 * N(c / a) - 2 * T / a * N(T) >= c * c / (a * (2 * a + 1))
    checks['(a)'] = ok_a
    conds = dict(C2=beta(c) <= c / 8, C5=Gq <= c / 8, C6=(2 * c >= 1) or (Fr(1, 2) - c <= c / 4))
    return checks, conds, float(8 * a * a * J)



def stress(a, seed, n):
    rng = random.Random(seed)
    A = Fr(a)
    worst = {}
    for i in range(n):
        if i == 0:
            mu, q, _ = gstar(A); kind = 'gstar'
        else:
            kind, mu, q = adversarial(a, rng)
        col = Colouring(A, mu, q)
        c = col.balanced_c()
        if c is None:
            continue
        J = col.J()
        LB = c * c / (A * (2 * A + 1)) + H_geom(A, c)
        gap = 8 * A * A * (J - LB)
        if kind not in worst or gap < worst[kind][0]:
            worst[kind] = (gap, float(8 * A * A * J), float(c))
    mn = min(worst.values(), key=lambda t: t[0])
    print(f"[final] a={a} seed={seed} n={n}: min 8a^2(J - LB) = {float(mn[0]):+.4e}"
          f"  (f = {mn[1]:.6f}, c = {mn[2]:.6f});  at g*: {float(worst['gstar'][0]):+.4e}")
    for k, (g, f, c) in sorted(worst.items(), key=lambda t: t[1][0]):
        print(f"     {k:8s} {float(g):+.4e}")
    return mn[0] >= 0


def chains(a, seed, n):
    rng = random.Random(seed)
    fails = {}; cnt = 0; condfail = 0; id1 = id2 = Fr(0)
    for i in range(n):
        kind, mu, q = adversarial(a, rng)
        A = Fr(a)
        col = Colouring(A, mu, q)
        c = col.balanced_c()
        if c is None:
            continue
        J = col.J(); E = col.minRRBB(Fr(0), A); W = col.W_coupled()
        id1 = max(id1, abs(J - E - W))
        Dh = half_square(col, A / 2)
        lin, G, Pm, Pp, KP = identity_terms(col, c, A / 2)
        id2 = max(id2, abs(Dh - (lin + 2 * c * G + G * G - Pm - Pp - KP)))
        res = chain(a, mu, q)
        checks, conds, f = res
        cnt += 1
        if not all(conds.values()):
            condfail += 1
        for k, v in checks.items():
            if not v:
                fails.setdefault(k, []).append(kind)
    print(f"[chain] a={a} seed={seed}: {cnt} colourings ({condfail} violate (ii)-(iv)); "
          f"max|J-(E+W)| = {float(id1):.1e}, max|(B3)| = {float(id2):.1e}; "
          + ("all inequalities hold" if not fails else f"FAILURES {fails}"))
    return not fails and id1 == 0 and id2 == 0


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'all':
        ok = True
        print("balanced_check.py: exact rational checks of SECOND_ORDER.md section 6")
        for a in (8, 16, 32):
            ok &= chains(a, 3, 150)
        for a in (8, 16, 32, 64):
            for seed in (1, 2):
                ok &= stress(a, seed, 400)
        print("ALL OK" if ok else "SOME CHECK FAILED")
    else:
        a = int(sys.argv[1]) if len(sys.argv) > 1 else 8
        seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
        n = int(sys.argv[3]) if len(sys.argv) > 3 else 100
        chains(a, seed, n)
        stress(a, seed, n)
