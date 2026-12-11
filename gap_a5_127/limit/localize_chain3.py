"""Sharper chain (report 8.21).  Pairing Pen1 against P3 point by point:
  F >= 2T^2 + int_0^{th y} [2(y-2s) - 4(T-s)_+ - 2s/a] dmu(s) - 4M^2,   T = th y / a,
  bracket >= beta*y with beta = 2 - th(4 + 2/a) > 0 for th < a/(2a+1).   Hence (small-root branch)
  M = mu(th y) <= 2F*/(beta y)   and   F >= 2T^2  =>  y >= c eps^2 impossible once 2T^2 > F*.
PMP condition (case y >= eps^2):  2eps^2 - Y(1+2/a) - 4|E|/a - Y/a^2 > 0,
  |E| <= (y - eps^2 + M_E)/(2 - 1/a),  valid when 2 th_E y - M_E >= (y - eps^2) + z2/a, z2 = (2y-eps^2)/(2-1/a)."""
from fractions import Fraction as Fr
import sys
def chain(a, ngrid=40):
    eps = Fr(1, a); D = 8*a**3+4*a**2-2*a+1; Fs = Fr(4, a**3*D)
    thmax = Fr(a, 2*a+1)
    # c_max: 2 (th y / a)^2 > F* with th -> thmax (strict inequality, take th = thmax*(1-1e-6))
    th1 = thmax*(1 - Fr(1, 10**6))
    cmax_sq = Fs*a*a/(2*th1*th1) / eps**4
    # exact sqrt not needed: compare squares; use float for display and a rational upper bound
    import math
    cmax = Fr(math.isqrt(int(cmax_sq*10**12)) + 1, 10**6)
    ths = [Fr(k, 400) for k in range(1, 400) if Fr(k, 400) < thmax]
    def margin(y):
        Y = max(y, eps**2); best = None
        for th in ths:
            beta = 2 - th*(4 + Fr(2, a)); M = 2*Fs/(beta*y)
            z2 = (2*y - eps**2)/(2 - Fr(1, a))
            if z2 > th*y and 2*th*y - M < (y - eps**2) + z2/a: continue
            E = (y - eps**2 + M)/(2 - Fr(1, a))
            m = 2*eps**2 - Y*(1+Fr(2, a)) - 4*E/a - Y/a**2
            if best is None or m > best: best = m
        return best
    ms = [margin(eps**2 + (cmax-1)*eps**2*Fr(k, ngrid)) for k in range(0, ngrid+1)] if cmax > 1 else [margin(eps**2)]
    return cmax, (None if any(m is None for m in ms) else min(ms)*a*a)
bad = []
for a in ([int(x) for x in sys.argv[1:]] or list(range(3, 128))):
    c, m = chain(a)
    ok = m is not None and m > 0
    if not ok: bad.append(a)
    if a in (3, 4, 5, 6, 10, 20, 63, 127) or not ok:
        print(f"a={a}: c_max={float(c):.4f}, worst PMP margin/eps^2 = " + ("no valid theta" if m is None else f"{float(m):+.4f}"))
print("fails:", bad)
