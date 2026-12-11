"""Improved chain (sum of penalties, report 8.21).  Exact rationals.
(1) F >= Pen1 + P3 >= 2T^2 + M(2(1-2th)y - 6T - 4M),  T = th*y/a,  M = mu(th*y) <= 2F*/((1-2th)y).
    If the bracket >= 0 and 2T^2 > F*, then F > F*.  c_max(a): least c such that y >= c eps^2 is impossible.
(2) PMP margin at worst y in [eps^2, c_max eps^2]:
    need  2eps^2 - Y(1+2/a) - 4|E|/a - Y/a^2 > 0,   |E| <= (y - eps^2 + M_E)/(2 - 1/a)  [z < th_E y part]
    the z in [th_E y, z2] part is empty when 2 th_E y - M_E >= (y-eps^2) + z2/a, z2 = (2y-eps^2)/(2-1/a);
    z >= z2 is empty since Delta0(z) >= 2z - Y (P(Y) = 0), and z >= Y gives Delta0 = Y.
    Case y < eps^2 (Y = eps^2): P(eps^2)=rho >= 0 enters k(0) with + and |E| <= (rho+M)/(2-1/a): net >= 0 for a>=3,
    so condition there is eps^2(1+2/a+1/a^2) + 4M/(a(2-1/a)) < 2 eps^2."""
from fractions import Fraction as Fr
import sys
def chain(a):
    eps = Fr(1, a); D = 8*a**3+4*a**2-2*a+1; Fs = Fr(4, a**3*D)
    ths = [Fr(k, 400) for k in range(1, 200)]
    def impossible(c):
        y = c*eps**2
        for th in ths:
            T = th*y/a; M = 2*Fs/((1-2*th)*y)
            if 2*(1-2*th)*y - 6*T - 4*M >= 0 and 2*T*T > Fs: return True
        return False
    lo, hi = Fr(1, 2), Fr(3)
    assert impossible(hi)
    for _ in range(40):
        mid = (lo+hi)/2
        if impossible(mid): hi = mid
        else: lo = mid
    cmax = hi
    def margin(y):
        Y = max(y, eps**2); best = None
        for th in ths:
            M = 2*Fs/((1-2*th)*y)
            # z in [th y, z2]: need 2 th y - M >= (y-eps^2) + z2/a; z >= z2 handled by Delta0(z) >= 2z - Y (P(Y)=0); z >= Y: Delta0 = Y
            z2 = (2*y - eps**2)/(2 - Fr(1, a))
            if z2 > th*y and 2*th*y - M < (y - eps**2) + z2/a: continue
            if y >= eps**2: E = (y - eps**2 + M)/(2 - Fr(1, a))
            else: E = M/(2 - Fr(1, a))
            m = 2*eps**2 - Y*(1+Fr(2, a)) - 4*E/a - Y/a**2
            if best is None or m > best: best = m
        return best
    # margin is decreasing in y for y >= eps^2 (checked on a grid), worst at y = cmax eps^2
    grid = [eps**2 + (cmax-1)*eps**2*Fr(k, 20) for k in range(0, 21)]   # case y >= eps^2 only
    ms = [margin(y) for y in grid]
    if any(m is None for m in ms): return cmax, None
    return cmax, min(ms)*a*a
for a in ([int(x) for x in sys.argv[1:]] or [3, 4, 5, 6, 8, 10, 20, 63, 127]):
    c, m = chain(a)
    print(f"a={a}: c_max={float(c):.4f}, worst PMP margin/eps^2 = " + ("no valid theta" if m is None else f"{float(m):+.4f}"))
