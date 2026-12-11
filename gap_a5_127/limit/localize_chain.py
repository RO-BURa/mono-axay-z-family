"""Chain: (1) last zero y = c eps^2 with F < F*  =>  c < c_max(a)  (penalty bound, as in report 8.20 with U >= y - 2s);
(2) then k(x) + min(0,P(x/a)) > 0 on [0, Y/a]  (PMP => G = -1 there).  Exact rationals, scan theta.
Bounds used (sigma0 either sign):
  e = F*/(2 (1-2 th) y),  T = th y / a,  P3 >= 4[(T-e)^2/2 - T(e/2+e/a)]   ->  need P3 >= F* for contradiction
  k(0) >= 2 eps^2 - Y(1+2/a) - 4|E|/a,  |E| <= (y - eps^2 + th y/a + e)/2  (needs 2 th y - e >= y/2)
  N+ <= (Y - th y) + a e/2 + e,   need k(0) - (2/a) N+ - Y/a^2 > 0."""
from fractions import Fraction as Fr
def run(a, verbose=False):
    eps = Fr(1, a); D = 8*a**3+4*a**2-2*a+1; Fs = Fr(4, a**3*D)
    ths = [Fr(k, 100) for k in range(26, 50)]
    # (1) c_max: smallest c such that for all c' >= c some theta gives contradiction (P3 lb monotone in c)
    def contra(c):
        y = c*eps**2
        for th in ths:
            e = Fs/(2*(1-2*th)*y); T = th*y/a
            if T > e and 4*((T-e)**2/2 - T*(e/2+e/a)) > Fs: return th
        return None
    lo, hi = Fr(1), Fr(4)
    if contra(hi) is None: return None
    for _ in range(40):
        mid = (lo+hi)/2
        if contra(mid) is None: lo = mid
        else: hi = mid
    cmax = hi
    # (2) PMP condition at worst y in [eps^2, cmax eps^2] (monotone in y -> check y = cmax eps^2), best theta
    y = cmax*eps**2; Y = max(y, eps**2)
    ef = lambda th: Fs/(2*(1-2*th)*y)
    Eb = min((y - eps**2 + th*y/a + ef(th))/2 for th in ths if 2*th*y - ef(th) >= y/2)
    Nb = min((Y - th*y) + a*ef(th)/2 + ef(th) for th in [Fr(k, 100) for k in range(1, 50)])
    k0 = 2*eps**2 - Y*(1+Fr(2, a)) - 4*Eb/a
    best = (k0 - Fr(2, a)*Nb - Y/a**2, None)
    return cmax, best
import sys
for a in ([int(x) for x in sys.argv[1:]] or [5, 6, 7, 8, 10, 12, 16, 20, 30, 40, 63, 127]):
    r = run(a)
    if r is None: print(a, "no c_max <= 4"); continue
    cmax, best = r
    print(f"a={a}: c_max={float(cmax):.4f}, PMP margin/eps^2 = {float(best[0]*a*a) if best else None:.4f} (separate thetas)")
