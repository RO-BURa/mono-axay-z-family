"""Continuum formulation of delta_3 (Erdos #1186, k=3).

mono(f) = 1/4 [ T + sum_{i<j} Q_ij f_i f_j ],  Q_ij = [2j-i<=n] + [2i-j>=1] + [j-i even]
[j-i even] part = 1/4 (sum f)^2 + 1/4 (sum (-1)^i f_i)^2 - n/2   (alternating part >= 0)

Continuum (g = local average of f, values in [-1,1]):
  delta_3 = 1/16 + 1/4 * min_g Phi(g),
  Phi(g)  = iint_{[0,1]^2} k(x,y) g(x) g(y),  k = A/2 + 1/4,
  A(x,y)  = [2 max - min <= 1] + [2 min - max >= 0].
"""
from fractions import Fraction as F


def clip(poly, a, b, c):
    """Clip polygon (list of (x,y)) by half-plane a x + b y <= c (exact)."""
    out = []
    n = len(poly)
    for i in range(n):
        P = poly[i]; Q = poly[(i + 1) % n]
        vp = a * P[0] + b * P[1] - c
        vq = a * Q[0] + b * Q[1] - c
        if vp <= 0:
            out.append(P)
        if (vp < 0 < vq) or (vq < 0 < vp):
            t = vp / (vp - vq)
            out.append((P[0] + t * (Q[0] - P[0]), P[1] + t * (Q[1] - P[1])))
    return out


def area(poly):
    s = F(0)
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]; x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


def rect_area(x0, x1, y0, y1, hps):
    poly = [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
    for (a, b, c) in hps:
        poly = clip(poly, a, b, c)
        if not poly:
            return F(0)
    return area(poly)


def A_int(x0, x1, y0, y1):
    """iint over rectangle of A(x,y) (exact)."""
    s = F(0)
    # region x<y  :  -x + y >= 0  ->  x - y <= 0
    s += rect_area(x0, x1, y0, y1, [(1, -1, 0), (-1, 2, 1)])     # 2y - x <= 1
    s += rect_area(x0, x1, y0, y1, [(1, -1, 0), (-2, 1, 0)])     # 2x - y >= 0  <=> -2x + y <= 0
    # region y<x
    s += rect_area(x0, x1, y0, y1, [(-1, 1, 0), (2, -1, 1)])     # 2x - y <= 1
    s += rect_area(x0, x1, y0, y1, [(-1, 1, 0), (1, -2, 0)])     # 2y - x >= 0  <=> x - 2y <= 0
    return s


def k_int(x0, x1, y0, y1):
    return A_int(x0, x1, y0, y1) / 2 + (x1 - x0) * (y1 - y0) / 4


def phi_step(breaks, vals):
    """Phi for step function: value vals[i] on [breaks[i], breaks[i+1]]."""
    s = F(0)
    m = len(vals)
    for i in range(m):
        for j in range(m):
            s += vals[i] * vals[j] * k_int(breaks[i], breaks[i + 1], breaks[j], breaks[j + 1])
    return s


if __name__ == "__main__":
    L = [28, 6, 28, 37, 59, 116, 116, 59, 37, 28, 6, 28]
    n = sum(L)
    br = [F(0)]
    for l in L:
        br.append(br[-1] + F(l, n))
    vals = [F(1) if i % 2 == 0 else F(-1) for i in range(12)]
    ph = phi_step(br, vals)
    print("Phi(PRS) =", ph, float(ph), " expected -5/137 =", -5 / 137)
    d = F(1, 16) + ph / 4
    print("delta =", d, float(d), " 117/2192 =", F(117, 2192))
    print("const g=1:", phi_step([F(0), F(1)], [F(1)]))
