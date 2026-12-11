# Exact evaluation of reduced inner functional J (Y = eps^2) on 3-piece monotone G.
# All integrands are piecewise linear in z between breakpoints -> trapezoid is exact.
from fractions import Fraction as Fr
def mk(a):
    a=Fr(a); e=1/a; D=8*a**3+4*a**2-2*a+1; return a,e,D,Fr(4)/(a**3*D),-(1-2/a)
def J(A,x1,x2):
    a,e,D,Fs,G0=mk(A); E2=e*e
    def G(z): return -1 if z<x1 else (G0 if z<x2 else 1)
    def P(z):
        if z<=x1: return -z
        if z<=x2: return -x1+G0*(z-x1)
        return -x1+G0*(x2-x1)+(z-x2)
    rho=P(E2)
    knots={Fr(0),E2,x1,x2,e**3,E2-e**3}
    # zeros of P on each piece
    for (lo,hi) in [(x1,x2),(x2,E2)]:
        s=(P(hi)-P(lo))/(hi-lo) if hi>lo else 0
        if s!=0:
            z0=lo-P(lo)/s
            if lo<z0<hi: knots.add(z0)
    if 0<a*rho<E2: knots.add(a*rho)
    # intersections rho - z/a = z - P(z) on each piece (P linear with slope s): rho - z/a - z + P(lo)+s(z-lo)=0
    for (lo,hi) in [(Fr(0),x1),(x1,x2),(x2,E2)]:
        if hi<=lo: continue
        s=(P(hi)-P(lo))/(hi-lo); c=-1/a-1+s
        if c!=0:
            z0=(-(rho+P(lo)-s*lo))/c
            if lo<z0<hi: knots.add(z0)
    # intersection P = E2 - rho
    for (lo,hi) in [(x1,x2),(x2,E2)]:
        if hi<=lo: continue
        s=(P(hi)-P(lo))/(hi-lo)
        if s!=0:
            z0=lo+(E2-rho-P(lo))/s
            if lo<z0<hi: knots.add(z0)
    ks=sorted(k for k in knots if 0<=k<=E2)
    def h(z,side):
        p=P(z); g=G(z) if side>0 else G(z-Fr(1,10**30))
        mid=1 if (e**3<=z<=E2-e**3) else 0
        val=-4*max(-p,0)+4*mid*min(max(p,0),E2-rho)+(4/a)*min(max(rho-z/a,0),z-p)
        val+=(2/a)*z*max(G0-g,0)
        return val
    tot=Fr(0)
    for lo,hi in zip(ks,ks[1:]):
        if hi==lo: continue
        # evaluate at interior-limit: use values slightly inside via linear extrapolation from midpoint & quarter points
        m=(lo+hi)/2; q=(3*lo+hi)/4
        hm=h(m,1); hq=h(q,1); slope=(hm-hq)/(m-q)
        hlo=hm-slope*(m-lo); hhi=hm+slope*(hi-m)
        tot+=(hlo+hhi)/2*(hi-lo)
    return (E2-rho)**2+tot, rho
if __name__=="__main__":
    import sys
    for A in [5,10,20,63]:
        a,e,D,Fs,G0=mk(A); p=4*a/D; r=(4*a+2)/D
        v,rho=J(A,p,r); print(A,"J(g*)/F* =",v/Fs, float(v/Fs))
