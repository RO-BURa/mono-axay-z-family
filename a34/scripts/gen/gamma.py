"""Sharp constant for the within-cell term (exact, verified).

For a continuous piecewise-linear phi on [0,1] (nodes t_i, values v_i) define
   V(p) = sup { int_0^1 (g - G) phi : g in [-1,1], int g = G = 2p-1 } = 2 int_0^p (phi* - mean)
(phi* = decreasing rearrangement; bathtub principle).  We find gamma with
   V(p) <= gamma * 4p(1-p)  for all p in [0,1]
and VERIFY it exactly: V is piecewise quadratic, so on each piece Q(p) = V(p) - 4 gamma p(1-p)
is a quadratic polynomial whose maximum is checked at the endpoints and at its vertex.
Then |int_c (g-G_c) phi| <= gamma |c| (1 - G_c^2)   (also for -phi, by p <-> 1-p symmetry)."""
from fractions import Fraction as F


def rearrangement(ts, vs):
    """nodes (s_k, w_k) of the decreasing rearrangement of the PL function through (ts, vs)."""
    pieces = list(zip(ts, ts[1:], vs, vs[1:]))
    ys = sorted(set(vs), reverse=True)

    def meas_gt(y):                     # |{phi > y}|
        tot = F(0)
        for (t0, t1, u, w) in pieces:
            L = t1 - t0
            if u == w:
                if u > y:
                    tot += L
            else:
                hi, lo = max(u, w), min(u, w)
                if y < lo:
                    tot += L
                elif y < hi:
                    tot += L * (hi - y) / (hi - lo)
        return tot

    def flat_at(y):
        return sum((t1 - t0) for (t0, t1, u, w) in pieces if u == w == y)

    S, Wv = [], []
    for y in ys:
        a = meas_gt(y)
        S += [a, a + flat_at(y)]
        Wv += [y, y]
    # remove duplicate consecutive nodes
    out_s, out_w = [S[0]], [Wv[0]]
    for s, w in zip(S[1:], Wv[1:]):
        if s == out_s[-1]:
            out_w[-1] = w if w < out_w[-1] else out_w[-1]
            continue
        out_s.append(s); out_w.append(w)
    assert out_s[0] == 0 and out_s[-1] == 1, (out_s[0], out_s[-1])
    return out_s, out_w


def V_pieces(ts, vs):
    """list of (p0, p1, a, b, c): V(p) = a + b (p-p0) + c (p-p0)^2 on [p0,p1]."""
    mean = sum((t1 - t0) * (u + w) / 2 for t0, t1, u, w in zip(ts, ts[1:], vs, vs[1:]))
    s, w = rearrangement(ts, vs)
    out, V0 = [], F(0)
    for k in range(len(s) - 1):
        L = s[k + 1] - s[k]
        b = 2 * (w[k] - mean)
        c = (w[k + 1] - w[k]) / L        # 2 * slope/2
        out.append((s[k], s[k + 1], V0, b, c))
        V0 = V0 + b * L + c * L * L
    assert V0 == 0 or abs(V0) < F(1, 10 ** 30), V0     # V(1) = 0 exactly
    return out


def check_gamma(pieces, g):
    for (p0, p1, a, b, c) in pieces:
        # Q(p) = a + b t + c t^2 - 4 g (p0+t)(1-p0-t),  t in [0, L]
        A0 = a - 4 * g * p0 * (1 - p0)
        A1 = b - 4 * g * (1 - 2 * p0)
        A2 = c + 4 * g
        L = p1 - p0
        cand = [F(0), L]
        if A2 < 0:
            tv = -A1 / (2 * A2)
            if 0 < tv < L:
                cand.append(tv)
        for t in cand:
            if A0 + A1 * t + A2 * t * t > 0:
                return False
    return True


def gamma_const(ts, vs):
    """smallest 'nice' rational gamma (up to ~1e-9 relative) with V(p) <= gamma 4p(1-p), verified."""
    if max(vs) == min(vs):
        return F(0)
    pcs = V_pieces(ts, vs)
    # numeric estimate
    best = 0.0
    for (p0, p1, a, b, c) in pcs:
        for i in range(201):
            p = float(p0) + (float(p1) - float(p0)) * i / 200
            if 0 < p < 1:
                t = p - float(p0)
                val = float(a) + float(b) * t + float(c) * t * t
                best = max(best, val / (4 * p * (1 - p)))
    # limits at p -> 0, 1
    best = max(best, float(pcs[0][3]) / 4, -float(pcs[-1][3] + 2 * pcs[-1][4] * (pcs[-1][1] - pcs[-1][0])) / 4)
    g = F(best).limit_denominator(10 ** 9) * (1 + F(1, 10 ** 6)) + F(1, 10 ** 12)
    for _ in range(60):
        if check_gamma(pcs, g):
            return g
        g = g * (1 + F(1, 10 ** 3)) + F(1, 10 ** 9)
    raise RuntimeError("gamma verification failed")


if __name__ == "__main__":
    # tests: linear -> osc/4; step-like -> ~osc/2; triangle case -> 3 osc / 8
    one = F(1)
    print(float(gamma_const([F(0), one], [F(0), one])), "expect 0.25")
    print(float(gamma_const([F(0), F(1, 2), F(1, 2) + F(1, 10 ** 6), one], [F(0), F(0), one, one])), "expect ~0.5")
    print(float(gamma_const([F(0), F(1, 2), one], [one, F(0), F(0)])), "expect 0.375")
