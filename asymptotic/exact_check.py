"""The exact value J_min(a) = a/D, D = 8a^3 + 4a^2 - 2a + 1: exact rational checks
(SECOND_ORDER.md section 8, Lean files Bal12-Bal16).

Uses the model and the test colourings of balanced_check.py (xi-units, r = mu/a + (1-1/a) q).
With a balanced point c (Q(2c) = c), beta(x) = x - Q(x), beta = beta(c), T = 2 beta, k = a/(a-1),
N(x) = int_0^x (1 - mu), Bq(x) = (1-1/a) int_0^x (1 - q), g = (1-1/a) int_{2c}^{a/2} q,
M_mu = (1/a) int_c^{2c} mu, top = max(2c, 1), M2 = (1/a) int_{2c}^{top} mu, delta = 1/2 - c:

  [1] g*:  J(g*) = a/D exactly, and the closed form of the bound J_star at (A*, B*, 1/D) is a/D.
  [2] the new estimates, each under its own hypotheses (Lean names in brackets):
        (W)  W0 on [s,t] >= (s - 2 beta(t)) (1/a) int_{as}^{at} mu,  [s,t] = [c/a,2c/a], [2c/a,top/a] [W0_seg]
        (R)  2T(c - Q(2c-T)) + k beta^2 <= 2 int_c^{2c} r(s)(s-c) + 2k beta M_mu   (beta <= c/8)  [red_above5]
        (P)  Phi0 + N(c)^2/(a(a-1)) - psi(c/2) N(c/2) >= c^2/((a+1)(2a-1))                         [phi5_excess]
        (H)  W1 + Ext >= a(1-2c)^2/(2a+1) - 2(1-2c)(M2 + g + beta(a(1-2c)))
             (2/5 <= c < 1/2, RRe <= BBe on [2ac, a])                                              [H5_bound]
        (C)  case A (beta <= c/(5a)) with (i)-(iii):
             J >= c^2/((a+1)(2a-1)) + W1 + Ext + (c/3)Bq(c/2) + c g + (c/(2a))N(c/2)
                  + (2c/a - 2 beta(top/a)) M2                                                      [bal_core5]
        (B)  with (i)-(iii): J >= c^2/(a(2a+1)) + beta^2 + W1 + Ext + (c/3)Bq(c/2) + c g          [bal_coreB]
  [3] final:  J >= c^2/((a+1)(2a-1)) + a(1-2c)_+^2/(2a+1) in case A, and J >= a/D for every test colouring.
  [4] symbolic identities (sympy): the minimum over c is exactly a/D; int_min_phi5; int_min_H.
"""
from fractions import Fraction as Fr
import random
import sys
from balanced_check import (Colouring, gstar, adversarial, perturbed, mass, restrict, conv_fn,
                            integrate_linear_pieces, value)
from third_check import simple_upper, lin_hi


def Dst(a):
    return 8 * a ** 3 + 4 * a ** 2 - 2 * a + 1


def Wseg(col, s, t, kind):
    """int_s^t mu(a w) P_+ (kind 'pos') or (1 - mu(a w)) P_- (kind 'neg')"""
    a = col.a
    if t <= s:
        return Fr(0)
    pts = sorted({k for k in {x for x, _ in col.Qk} | col.zk if s < k < t} | {s, t})
    tot = Fr(0)
    for p, qq in zip(pts, pts[1:]):
        m = value(col.mu, a * (p + qq) / 2)
        if kind == 'pos':
            tot += m * integrate_linear_pieces({p, qq}, col.P, p, qq, 'pos')
        else:
            tot += (1 - m) * integrate_linear_pieces({p, qq}, col.P, p, qq, 'neg')
    return tot


def check_gstar():
    ok = True
    for a in (2, 4, 8, 16, 32, 64, 128):
        A = Fr(a)
        mu, q, _ = gstar(A)
        J = Colouring(A, mu, q).J()
        good = J == A / Dst(A)
        ok &= good
        print(f"[g*] a={a}: J(g*) = a/D exactly: {good};  8a^2 J = {float(8 * A * A * J):.12f}")
    return ok


def chain(a, mu, q):
    A = Fr(a); a = A
    col = Colouring(a, mu, q)
    c = col.balanced_c()
    if c is None:
        return None
    J = col.J(); Y = a / 2
    k = a / (a - 1)
    beta = lambda x: x - col.Q(x)
    b = beta(c); T = 2 * b
    nu = [(x0, x1, 1 - v) for x0, x1, v in mu]
    N = lambda x: mass(nu, Fr(0), x)
    Bq = lambda x: (1 - 1 / a) * mass(q, Fr(0), x, lambda v: 1 - v)
    g = (1 - 1 / a) * mass(q, 2 * c, Y)
    Mmu = mass(mu, c, 2 * c) / a
    top = max(2 * c, Fr(1))
    M2 = mass(mu, 2 * c, top) / a
    d = Fr(1, 2) - c
    hyp = b <= c / 8 and g <= c / 8 and c >= Fr(2, 5) and 4 * c + 2 * (col.Q(Y) - c) <= Y
    caseA = b <= c / (5 * a) and (2 * c >= 1 or d <= c / (4 * a))
    res = {}
    # (W) W0 on [c/a, 2c/a] and [2c/a, top/a]
    res['W'] = (Wseg(col, c / a, 2 * c / a, 'pos') >= (c / a - 2 * beta(2 * c / a)) * Mmu
                and Wseg(col, 2 * c / a, top / a, 'pos') >= (2 * c / a - 2 * beta(top / a)) * M2)
    # (R) red_above5, under beta <= c/8
    if b <= c / 8:
        m = c - col.Q(2 * c - T)
        res['R'] = 2 * T * m + k * b * b <= lin_hi(col.r, c) + 2 * k * b * Mmu
    # (P) phi5_excess with T1 = c/2
    Phi0 = Fr(0)
    for x0, x1, v in mu:
        l, h = x0, min(x1, c)
        if l < h:
            Phi0 += v * (h * h - l * l) / 2 / a ** 2 + 2 / a * (1 - v) * ((c - l) ** 2 - (c - h) ** 2) / 2
    psi = 2 / a * (c - c / 2) - (c / 2) / a ** 2
    res['P'] = Phi0 + N(c) ** 2 / (a * (a - 1)) - psi * N(c / 2) >= c * c / ((a + 1) * (2 * a - 1))
    # W1 and Ext
    v0 = min(2 * c, Fr(1))
    W1 = Wseg(col, v0, Fr(1), 'neg')
    rY = restrict(col.r, Y); bY = [(x0, x1, 1 - w) for x0, x1, w in rY]
    k1, RRh = conv_fn(rY, rY); k2, BBh = conv_fn(bY, bY)
    kn = col.knots | k1 | k2
    RRe = lambda w: col.RR(w) - RRh(w); BBe = lambda w: col.BB(w) - BBh(w)
    Ext = integrate_linear_pieces(kn, BBe, Y, 2 * Y, 'id') - \
        integrate_linear_pieces(kn, lambda w: RRe(w) - BBe(w), Y, 2 * Y, 'neg')
    # (H) H5_bound, under 2/5 <= c < 1/2 and RRe <= BBe on [2ac, a]
    if Fr(2, 5) <= c < Fr(1, 2):
        hext = integrate_linear_pieces(kn, lambda w: RRe(w) - BBe(w), 2 * a * c, a, 'pos') == 0
        if hext:
            res['H'] = W1 + Ext >= a * (1 - 2 * c) ** 2 / (2 * a + 1) \
                - 2 * (1 - 2 * c) * (M2 + g + beta(a * (1 - 2 * c)))
    if hyp:
        # (B) bal_coreB
        res['B'] = J >= c * c / (a * (2 * a + 1)) + b * b + W1 + Ext + c / 3 * Bq(c / 2) + c * g
        if caseA:
            # (C) bal_core5 and the final bound
            res['C'] = J >= c * c / ((a + 1) * (2 * a - 1)) + W1 + Ext + c / 3 * Bq(c / 2) + c * g \
                + c / (2 * a) * N(c / 2) + (2 * c / a - 2 * beta(top / a)) * M2
            res['F'] = J >= c * c / ((a + 1) * (2 * a - 1)) + (a * (1 - 2 * c) ** 2 / (2 * a + 1) if 2 * c < 1 else 0)
    res['J'] = J >= a / Dst(a)
    return res, hyp, caseA


def run(a, seed, n):
    rng = random.Random(seed)
    fails = {}; cnt = 0; nA = 0; nh = 0; tested = {}
    for i in range(n):
        if i == 0:
            mu, q, _ = gstar(Fr(a)); kind = 'gstar'
        elif i == 1:
            mu, q, _ = simple_upper(a); kind = 'simple'
        elif i % 3 == 0:
            kind = rng.choice(['blur', 'defects', 'mudef', 'mix', 'shiftc'])
            mu, q = perturbed(a, rng, kind)
        else:
            kind, mu, q = adversarial(a, rng)
        out = chain(a, mu, q)
        if out is None:
            continue
        res, hyp, caseA = out
        cnt += 1; nh += hyp; nA += (hyp and caseA)
        for kk, vv in res.items():
            tested[kk] = tested.get(kk, 0) + 1
            if not vv:
                fails.setdefault(kk, []).append(kind)
    counts = ', '.join(f"{kk}:{tested[kk]}" for kk in sorted(tested))
    print(f"[chain] a={a} seed={seed}: {cnt} colourings ({nh} with (i)-(iii), {nA} of them in case A); "
          f"tested {counts}; " + ("all hold" if not fails else f"FAILURES {fails}"))
    return not fails


def check_symbolic():
    import sympy as sp
    a, c, x, w = sp.symbols('a c x w', positive=True)
    D = Dst(a)
    ok = True
    # the minimum over c of c^2/((a+1)(2a-1)) + a(1-2c)^2/(2a+1): with p = (a+1)(2a-1), q = 2a+1,
    # (difference) * p q D = (c D - 2 a p)^2
    p, qq = (a + 1) * (2 * a - 1), 2 * a + 1
    diff = c ** 2 / p + a * (1 - 2 * c) ** 2 / qq - a / D
    e1 = sp.simplify(diff * p * qq * D - (c * D - 2 * a * p) ** 2) == 0
    # int_min_phi5
    W = c / p
    s = 2 * a ** 2 * W
    val = sp.integrate(x / a ** 2, (x, 0, s)) + sp.integrate(2 / a * (c - x) + 2 * W / a, (x, s, c))
    e2 = sp.simplify(val - (c ** 2 / p + (a - 1) * W ** 2 / a)) == 0
    # int_min_H
    wc = (2 * a + 2 * c) / (2 * a + 1)
    H = sp.integrate(w - 2 * c, (w, 2 * c, wc)) + sp.integrate(2 * a * (1 - w), (w, wc, 1))
    e3 = sp.simplify(H - a * (1 - 2 * c) ** 2 / (2 * a + 1)) == 0
    # J_star closed form at (A*, B*, 1/D)
    A_, B_, t = 4 * a ** 3 / D, (4 * a ** 3 + 2 * a ** 2) / D, 1 / D
    U = A_ ** 2 / (2 * a ** 2) + (B_ - A_) ** 2 / (2 * a ** 2) + (1 - t - A_ - B_) ** 2 / a \
        + ((B_ - A_) ** 2 - (2 * B_ - 1 + t) ** 2) / (2 * a ** 2) \
        + (1 - 1 / a) ** 2 * (2 * B_ - 1 + t) ** 2 / 2 + a * t ** 2
    e4 = sp.simplify(U - a / D) == 0
    for name, e in (('final_arith5: (difference) p q D = (cD - 2ap)^2', e1), ('int_min_phi5', e2),
                    ('int_min_H', e3), ('J_star at (A*, B*, 1/D) = a/D', e4)):
        print(f"[symbolic] {name}: {e}")
        ok &= e
    return ok


if __name__ == '__main__':
    ok = check_gstar()
    ok &= check_symbolic()
    if len(sys.argv) > 1 and sys.argv[1] == 'all':
        for a in (16, 32, 64):
            for seed in (1, 2):
                ok &= run(a, seed, 240)
    else:
        a = int(sys.argv[1]) if len(sys.argv) > 1 else 16
        ok &= run(a, 1, 80)
    print("ALL OK" if ok else "SOME CHECK FAILED")
