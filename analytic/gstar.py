"""ax + ay = z, continuum in the x-range scale (positions / N, N = n/a).
 r(s)   : red density of ALL integers at s in [0,1] (x,y live here)
 rho(w) : red density of the multiples a*w (w in [0,1]; z = a*w),  coupling r(s) = rho(s/a)/a + (1-1/a) q(s)
 Mono/N^2 = 1/2 - Nxy - Nxz,  Nxy = 1/2 iint_{s+t<=1} b(r(s),r(t)),  Nxz = iint_{s<w} b(r(s),rho(w)),  b(p,q)=p+q-2pq
Conjecture: min Mono/N^2 = 1/(a D),  D = 8a^3+4a^2-2a+1   (i.e. #mono ordered solutions ~ n^2/(a^3 D))."""
from fractions import Fraction as F

def step(bps, vals):
    return (list(bps), list(vals))       # vals[i] on [bps[i], bps[i+1])
def gstar(a):
    D = 8 * a**3 + 4 * a**2 - 2 * a + 1
    al, be, ga = F(4 * a * a, D), F(4 * a * a + 2 * a, D), F(D - 1, D)
    r = step([F(0), al, be, ga, F(1)], [F(1), 1 - F(1, a), F(0), F(1, a)])
    rho = step([F(0), F(4 * a, D), F(8 * a * a + 4 * a - 2, D), F(1)], [F(1), F(0), F(1)])
    q = step([F(0), be, F(1)], [F(1), F(0)])
    return D, r, rho, q

def tri_area(x0, x1, y0, y1, c=F(1)):
    """area of {(s,t) in [x0,x1]x[y0,y1] : s + t <= c}"""
    # integrate over s: length of t in [y0, min(y1, c - s)]
    pts = sorted(set([x0, x1] + [v for v in (c - y1, c - y0) if x0 < v < x1]))
    tot = F(0)
    for p, q in zip(pts, pts[1:]):
        f = lambda s: max(F(0), min(y1, c - s) - y0)
        tot += (q - p) * (f(p) + f(q)) / 2          # linear on each piece
    return tot
def lt_area(x0, x1, y0, y1):
    """area of {(s,w) in [x0,x1]x[y0,y1] : s < w}"""
    pts = sorted(set([x0, x1] + [v for v in (y0, y1) if x0 < v < x1]))
    tot = F(0)
    for p, q in zip(pts, pts[1:]):
        f = lambda s: max(F(0), y1 - max(y0, s))
        tot += (q - p) * (f(p) + f(q)) / 2
    return tot
b = lambda p, q: p + q - 2 * p * q
def pieces(st):
    bps, vals = st
    return [(bps[i], bps[i + 1], vals[i]) for i in range(len(vals))]
def Nxy(r):
    return F(1, 2) * sum(b(u, v) * tri_area(p0, p1, q0, q1) for (p0, p1, u) in pieces(r) for (q0, q1, v) in pieces(r))
def Nxz(r, rho):
    return sum(b(u, v) * lt_area(p0, p1, q0, q1) for (p0, p1, u) in pieces(r) for (q0, q1, v) in pieces(rho))
def mono(r, rho):
    return F(1, 2) - Nxy(r) - Nxz(r, rho)
def coupled_r(a, rho, q):
    """r(s) = rho(s/a)/a + (1-1/a) q(s)  as a step function"""
    bps = sorted(set([x * a for x in rho[0] if x * a <= 1] + q[0] + [F(1)]))
    vals = []
    for p0, p1 in zip(bps, bps[1:]):
        m = (p0 + p1) / 2
        rv = next(v for (x0, x1, v) in pieces(rho) if x0 <= m / a < x1)
        qv = next(v for (x0, x1, v) in pieces(q) if x0 <= m < x1)
        vals.append(rv / a + (1 - F(1, a)) * qv)
    return (bps, vals)

if __name__ == "__main__":
    for a in range(1, 7):
        D, r, rho, q = gstar(a)
        rc = coupled_r(a, rho, q)
        ok = all(abs(next(v for (x0, x1, v) in pieces(rc) if x0 <= m < x1) - next(v for (x0, x1, v) in pieces(r) if x0 <= m < x1)) == 0
                 for m in [F(k, 997) for k in range(1, 997)])
        M = mono(r, rho)
        R = sum((p1 - p0) * u for (p0, p1, u) in pieces(r))
        print(f"a={a}: D={D}  Mono={M}  1/(aD)={F(1, a*D)}  equal={M == F(1, a*D)}  coupling ok={ok}  R={R}  Nxy={Nxy(r)}  Nxz={Nxz(r, rho)}")
