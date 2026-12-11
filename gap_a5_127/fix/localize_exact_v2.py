# Exact rational re-check of 8.21 (cases 2 and 3) and 8.22-2, with the discriminant (continuity) condition.
# Repairs review items N1, N2, N3. v2: reports the real closing margin (review2 m4, m5). No grid point is trusted: every y- or v-range is covered by monotone bounds.
from fractions import Fraction as Fr
import math, sys

def consts(a):
    a=Fr(a); e=1/a; D=8*a**3+4*a**2-2*a+1; return a,e,Fr(4)/(a**3*D)

def ratup(x,den=10**9):   # rational >= float x
    return Fr(math.ceil(x*den),den)

def disc_min(A,B,C,th):   # min of A t^2 + B t + C on [0,th], A>0
    tv=-B/(2*A)
    if 0<=tv<=th: return C-B*B/(4*A)
    return min(C, A*th*th+B*th+C)

def pairing_disc(a,y,th):
    # disc(t) = (y(2-kt))^2 - 16(F* - 2 t^2 y^2/a^2),  k = 4+2/a
    a_,e,Fs=consts(a); k=4+Fr(2,a)
    A=y*y*(k*k+Fr(32)/(a_*a_)); B=-4*k*y*y; C=4*y*y-16*Fs
    return disc_min(A,B,C,th)

def case2_from(a):
    """smallest checked y1 (rational) such that case 2 holds for every y >= y1 (up to eps/2)."""
    a_,e,Fs=consts(a); k=4+Fr(2,a); thmax=a_/(2*a_+1)
    cmax=math.sqrt(2*a*(2*a+1)**2/(8*a**3+4*a**2-2*a+1))
    c=cmax
    while True:
        y=ratup(c*float(e*e),10**15)
        th=ratup(a*math.sqrt(float(Fs)/2)/float(y),10**12)
        if th<thmax and 2*th*th*y*y/(a_*a_)>=Fs and pairing_disc(a,y,th)>0:
            return y,th
        c*=1+2e-5

def case3_interval(a,ylo,yhi):
    """case 3 on [ylo,yhi] (eps^2<=ylo): find theta; return (ok, info)."""
    a_,e,Fs=consts(a); k=4+Fr(2,a); thmax=a_/(2*a_+1); E2=e*e
    best=None
    for i in range(1,400):
        th=Fr(i,400)*thmax
        beta=2-th*k
        if pairing_disc(a,ylo,th)<=0: continue          # disc increasing in y
        f=Fs-2*th*th*ylo*ylo/(a_*a_)
        if f<=0: return True,("excluded by case-2 argument",th)
        Mb=2*f/(beta*ylo)                                 # M <= M_- <= 2(F*-2T^2)/(beta y), decreasing in y
        # validity condition for refined |E| bound (linear in y): check both ends
        valid=True
        for y in (ylo,yhi):
            z2=(2*y-E2)/(2-1/a_)
            assert z2>th*y      # always true: z2/y >= 1/(2-1/a) > 1/2 > th
            if 2*th*y-Mb<(y-E2)+z2/a_: valid=False
        if not valid: continue
        E=max((yhi-E2+Mb)/(2-1/a_),Mb)
        m=2*E2-yhi*(1+2/a_)-4*E/a_-yhi/(a_*a_)
        if m<=0: continue
        # sign + on (M, th y]: Pen1 on [th y, y] >= (th y - M)^2/2
        plus_ok = th*ylo>Mb and (th*ylo-Mb)**2/2>Fs
        # or sign-free crude bound |E| <= z2
        z2h=(2*yhi-E2)/(2-1/a_)
        crude=2*E2-yhi*(1+2/a_)-4*z2h/a_-yhi/(a_*a_)
        if plus_ok or crude>0:
            real = m if plus_ok else min(m,crude)   # margin that actually closes this interval
            if best is None or real>best[0]: best=(real,th,plus_ok,crude>0)
    return (best is not None), best

def case3(a,K=60):
    a_,e,Fs=consts(a); y1,_=case2_from(a); E2=e*e
    worst=None; pts=[E2+(y1-E2)*Fr(j,K) for j in range(K+1)]
    for lo,hi in zip(pts,pts[1:]):
        ok,info=case3_interval(a,lo,hi)
        if not ok:
            # refine once
            mid=(lo+hi)/2
            for l2,h2 in ((lo,mid),(mid,hi)):
                ok2,info2=case3_interval(a,l2,h2)
                if not ok2: return False,(float(l2/E2),float(h2/E2)),y1
                if isinstance(info2[0],Fr) and (worst is None or info2[0]<worst): worst=info2[0]
            continue
        if isinstance(info[0],Fr) and (worst is None or info[0]<worst): worst=info[0]
    return True,worst,y1

def rho_case(a):
    """8.22-2: rho > eps^2/3 (rho' = min(rho, eps^2/2)). bound1: F >= 2(rho'-v)^2. bound2 (pairing on E2):
       F >= 2(th v)^2 + v(4-6th) M - 4M^2 with continuity (disc>0 on [0,th])."""
    a_,e,Fs=consts(a); E2=e*e
    # find v1 by bisection in floats, verify exactly
    def ok2(v):
        th=ratup(math.sqrt(float(Fs)/2)/float(v),10**12)
        if th>=Fr(2,3) or 2*th*th*v*v<Fs: return False
        A=v*v*(36+32); B=-48*v*v; C=16*v*v-16*Fs
        return disc_min(A,B,C,th)>0
    lo,hi=1e-12,float(E2)
    for _ in range(80):
        mid=(lo+hi)/2
        if ok2(ratup(mid,10**18)): hi=mid
        else: lo=mid
    v1=ratup(hi*1.000001,10**18)
    assert ok2(v1)
    b1=2*(E2/3-v1)**2
    return b1>Fs, float(b1/Fs), float(v1/E2)

if __name__=="__main__":
    As=[int(x) for x in sys.argv[1:]] or list(range(5,128))
    bad=[]
    for a in As:
        ok3,w,y1=case3(a); okr,ratio,v1=rho_case(a)
        a_,e,Fs=consts(a)
        if not(ok3 and okr): bad.append(a)
        if a in (5,6,7,10,20,63,127) or not(ok3 and okr):
            print(f"a={a}: case2 from y={float(y1/(e*e)):.5f} eps^2; case3 ok={ok3} worst real margin={(float(w/(e*e)) if isinstance(w,Fr) else w)}; rho-case ok={okr} ratio={ratio:.3f} v1={v1:.4f}eps^2",flush=True)
    print("fail:",bad)
