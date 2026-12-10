"""Third-order term: exact rational checks (SECOND_ORDER.md section 7).

Uses the model and the test colourings of balanced_check.py (xi-units, r = mu/a + (1-1/a) q).
With a balanced point c (Q(2c) = c), beta = c - Q(c), T = 2 beta, N(x) = int_0^x (1 - mu):

  [1] upper bound: the colouring mu = 1_[0,A), q = 1_[0,B), rho = 1 with
        A = 2a^2/D', B = (2a^2 + a)/D', D' = 4a^2 + 2a - 1,   has   J = 1/(2D') exactly.
  [2] chain:  (R) red mass above c (if beta <= c/8):
                    2 int_c^{2c} r(s)(s-c) ds >= 2T (c - Q(2c-T)) + beta^2
              (P) Phi0 + (N(c)/a)^2 - psi(T1) N(T1) >= c^2 (a+1)/(a^2 (2a+3)),  T1 = max(T, c/a) <= c
              (C) J >= c^2 (a+1)/(a^2 (2a+3)) + W1 + Ext + (c/3) Bq(c/2) + c g  (under (i)-(iii))
  [3] final:  J >= c^2 (a+1)/(a^2 (2a+3)) + (1 - 2/a)(2 delta - delta/a)^2/2,  delta = (1/2 - c)_+
"""
from fractions import Fraction as Fr
import random
import sys
from balanced_check import (Colouring, gstar, adversarial, perturbed, from_breaks, mass, restrict,
                            conv_fn, integrate_linear_pieces, value, cumulative, pl_eval)


def simple_upper(a):
    a = Fr(a)
    Dp = 4 * a * a + 2 * a - 1
    A, B = 2 * a * a / Dp, (2 * a * a + a) / Dp
    mu = from_breaks(a, [(Fr(0), A, 1)], 0)
    q = from_breaks(a, [(Fr(0), B, 1)], 0)
    return mu, q, Dp


def third_LB(a, c):
    a = Fr(a)
    base = c * c * (a + 1) / (a * a * (2 * a + 3))
    if 2 * c >= 1:
        return base
    d = Fr(1, 2) - c
    return base + (1 - 2 / a) * (2 * d - d / a) ** 2 / 2


def lin_hi(r, c):
    """2 int_c^{2c} r(s)(s - c) ds"""
    t = Fr(0)
    for x0, x1, v in r:
        lo, hi = max(x0, c), min(x1, 2 * c)
        if lo < hi:
            t += v * ((hi - c) ** 2 - (lo - c) ** 2)
    return t


def chain3(a, mu, q):
    A = Fr(a); a = A
    col = Colouring(a, mu, q)
    c = col.balanced_c()
    if c is None:
        return None
    J = col.J()
    Y = a / 2
    beta = c - col.Q(c)
    T = 2 * beta
    nu = [(x0, x1, 1 - v) for x0, x1, v in mu]
    N = lambda x: mass(nu, Fr(0), x)
    Bq = lambda x: (1 - 1 / a) * mass(q, Fr(0), x, lambda v: 1 - v)
    g = (1 - 1 / a) * mass(q, 2 * c, Y)
    hyp = beta <= c / 8 and g <= c / 8 and c >= Fr(2, 5) and 4 * c + 2 * (col.Q(Y) - c) <= Y
    res = {}
    # (R), under its hypothesis beta <= c/8 (Lean: red_above)
    if beta <= c / 8:
        res['R'] = lin_hi(col.r, c) >= 2 * T * (c - col.Q(2 * c - T)) + beta ** 2
    # (P)
    T1 = max(T, c / a)
    if T1 <= c:   # hypothesis of phi3_excess
        Phi0 = Fr(0)
        for x0, x1, v in mu:
            l, h = x0, min(x1, c)
            if l < h:
                Phi0 += v * (h * h - l * l) / 2 / a ** 2 + 2 / a * (1 - v) * ((c - l) ** 2 - (c - h) ** 2) / 2
        psi = 2 / a * (c - T1) - T1 / a ** 2
        res['P'] = Phi0 + (N(c) / a) ** 2 - psi * N(T1) >= c * c * (a + 1) / (a * a * (2 * a + 3))
    # (C): J >= base + W1 + Ext + (c/3) Bq(c/2) + c g
    v = min(2 * c, Fr(1))
    pts = sorted({k for k in {x for x, _ in col.Qk} | col.zk if v < k < 1} | {v, Fr(1)})
    W1 = Fr(0)
    for p, qq in zip(pts, pts[1:]):
        m = value(col.mu, a * (p + qq) / 2)
        W1 += (1 - m) * integrate_linear_pieces({p, qq}, col.P, p, qq, 'neg')
    rY = restrict(col.r, Y); bY = [(x0, x1, 1 - w) for x0, x1, w in rY]
    k1, RRh = conv_fn(rY, rY); k2, BBh = conv_fn(bY, bY)
    kn = col.knots | k1 | k2
    RRe = lambda w: col.RR(w) - RRh(w); BBe = lambda w: col.BB(w) - BBh(w)
    Ext = integrate_linear_pieces(kn, BBe, Y, 2 * Y, 'id') - \
        integrate_linear_pieces(kn, lambda w: RRe(w) - BBe(w), Y, 2 * Y, 'neg')
    res['C'] = J >= c * c * (a + 1) / (a * a * (2 * a + 3)) + W1 + Ext + c / 3 * Bq(c / 2) + c * g
    return res, hyp


def check_upper():
    ok = True
    for a in (8, 16, 32, 64, 128):
        mu, q, Dp = simple_upper(a)
        col = Colouring(Fr(a), mu, q)
        J = col.J()
        A = Fr(a); D = 8 * A ** 3 + 4 * A ** 2 - 2 * A + 1
        good = J == 1 / (2 * Dp)
        ok &= good
        print(f"[upper] a={a}: J = 1/(2(4a^2+2a-1)) exactly: {good};  8a^2 J = {float(8 * A * A * J):.10f}"
              f"  (g*: 8a^3/D = {float(8 * A ** 3 / D):.10f})")
    return ok


def chains3(a, seed, n):
    rng = random.Random(seed)
    fails = {}; cnt = 0; hypfail = 0
    for i in range(n):
        if i % 3 == 0:
            kind = rng.choice(['blur', 'defects', 'mudef', 'mix', 'shiftc'])
            mu, q = perturbed(a, rng, kind)
        else:
            kind, mu, q = adversarial(a, rng)
        out = chain3(a, mu, q)
        if out is None:
            continue
        res, hyp = out
        cnt += 1
        hypfail += (not hyp)
        for k, v in res.items():
            if not v and (hyp or k != 'C'):   # (R), (P) are tested only under their own hypotheses
                fails.setdefault(k, []).append((kind, hyp))
    print(f"[chain3] a={a} seed={seed}: {cnt} colourings ({hypfail} violate the hypotheses); "
          + ("(R), (P), (C) hold" if not fails else f"FAILURES {fails}"))
    return not fails


def stress3(a, seed, n):
    rng = random.Random(seed)
    A = Fr(a)
    worst = None; cnt = 0; viol = []
    for i in range(n):
        if i == 0:
            mu, q, _ = gstar(A); kind = 'gstar'
        elif i == 1:
            mu, q, _ = simple_upper(a); kind = 'simple'
        elif i % 3 == 0:
            kind = rng.choice(['blur', 'defects', 'mudef', 'mix', 'shiftc'])
            mu, q = perturbed(a, rng, kind)
        else:
            kind, mu, q = adversarial(a, rng)
        col = Colouring(A, mu, q)
        c = col.balanced_c()
        if c is None:
            continue
        beta = c - col.Q(c)
        g = (1 - 1 / A) * mass(q, 2 * c, A / 2)
        hyp = beta <= c / 8 and g <= c / 8 and c >= Fr(2, 5) and (2 * c >= 1 or Fr(1, 2) - c <= c / 12)
        if not hyp:
            continue
        cnt += 1
        gap = 8 * A * A * (col.J() - third_LB(A, c))
        if gap < 0:
            viol.append(kind)
        if worst is None or gap < worst[0]:
            worst = (gap, kind)
    print(f"[final3] a={a} seed={seed}: {cnt} colourings satisfying the hypotheses; "
          f"min 8a^2(J - LB3) = {float(worst[0]):+.4e} = {float(worst[0] * A ** 3):.3f}/a^3 ({worst[1]})"
          + ("" if not viol else f"  VIOLATIONS {viol}"))
    return not viol


if __name__ == '__main__':
    ok = check_upper()
    if len(sys.argv) > 1 and sys.argv[1] == 'all':
        for a in (8, 16, 32):
            ok &= chains3(a, 5, 150)
        for a in (8, 16, 32, 64):
            for seed in (1, 2):
                ok &= stress3(a, seed, 400)
    else:
        a = int(sys.argv[1]) if len(sys.argv) > 1 else 8
        ok &= chains3(a, 5, 60)
        ok &= stress3(a, 1, 100)
    print("ALL OK" if ok else "SOME CHECK FAILED")
