# Local lemma data check in Lean normalization (AI Assistant).
import sys
sys.path.insert(0,__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'gen'))
from fractions import Fraction as Fr
from hfun_a import H

DATA = {
 3: dict(p1=Fr(12,247), p2=Fr(82,247), q=Fr(14,247),
         Z=dict(a=(Fr(25,988),Fr(71,988)), b=(Fr(32,741),Fr(4,57)), c=(Fr(305,988),Fr(483,988)), d=(Fr(79,247),Fr(1,3))),
         kap=dict(a=Fr(28,9), b=Fr(16,3), c=Fr(652,1395)), hfar=Fr(160,2223), r=Fr(5,494), Fs=Fr(4,6669)),
 4: dict(p1=Fr(16,569), p2=Fr(142,569), q=Fr(18,569),
         Z=dict(a=(Fr(131,9104),Fr(381,9104)), b=(Fr(241,9104),Fr(335,9104)), c=(Fr(2147,9104),Fr(3373,9104)), d=(Fr(2229,9104),Fr(1,4))),
         kap=dict(a=Fr(9,4), b=Fr(6), c=Fr(1133,4404)), hfar=Fr(1125,36416), r=Fr(75,18208), Fs=Fr(1,9104)),
}
def mx(x,y): return x if x>=y else y
def mn(x,y): return x if x<=y else y
class L:
    def __init__(s,a,p1,p2,q): s.a,s.p1,s.p2,s.q=Fr(a),p1,p2,q
    def gs0(s,x): return 1 if s.p1<=x<=s.p2 else -1
    def gs1(s,x): return 1 if s.q<=x<=1 else -1
    def PhiE(s,y): a=s.a; return -a*y+2*mx(0,mn(y,s.p2)-s.p1)+2*(a-1)*mx(0,mn(y,1)-s.q)
    def phiE(s,x): a=s.a; return -(1-a*x)+2*mx(0,s.p2-mx(a*x,s.p1))
    def psiE(s,t): return s.PhiE(mn(1/s.a,t/s.a))
    def hA(s,x): return s.PhiE(1/s.a-x)+s.phiE(x)
    def h0(s,x):
        ind = s.hA(x) if 0<=x<=1/s.a else 0
        return -Fr(4)/s.a**2*s.gs0(x)*(ind+s.psiE(x))
    def h1(s,x): return -Fr(4)/s.a**2*(s.a-1)*s.gs1(x)*s.hA(x)
    def Gs(s,x): return s.gs0(x)+(s.a-1)*s.gs1(x)
    def kOpt(s,x): return s.Gs(x)*s.PhiE(1/s.a-x)+2*s.Gs(x)*s.phiE(x)

def kinks(a,p1,p2,q):
    ia=Fr(1,a)
    PhiK=[p1,p2,q,Fr(1)]
    phiK=[p1/a,p2/a]
    K0={Fr(0),Fr(1),p1,p2,ia}
    K1={Fr(0),ia,q}
    for k in PhiK: K0.add(ia-k); K1.add(ia-k); K0.add(a*k)   # PhiE(1/a-x), psiE(x)=PhiE(x/a)
    for k in phiK: K0.add(k); K1.add(k)
    K0={k for k in K0 if 0<=k<=1}; K1={k for k in K1 if 0<=k<=ia}
    return sorted(K0), sorted(K1)

def lin_on(f,lo,hi):
    m1=lo+(hi-lo)/3; m2=lo+2*(hi-lo)/3
    c1=(f(m2)-f(m1))/(m2-m1); c0=f(m1)-c1*m1
    for t in [lo+(hi-lo)*Fr(k,17) for k in range(1,17)]:
        assert f(t)==c0+c1*t, (lo,hi,t)
    return c0,c1

if __name__=="__main__":
    for a,D in DATA.items():
        p1,p2,q=D['p1'],D['p2'],D['q']; S=L(a,p1,p2,q); Hh=H(a)
        # compare with hfun_a
        for x in [Fr(k,997) for k in range(998)]:
            assert S.h0(x)==Hh.h0(x), ('h0',a,x)
            if x<=Fr(1,a): assert S.h1(x)==Hh.h1(x), ('h1',a,x)
        K0,K1=kinks(a,p1,p2,q)
        print('a',a,'K0',[str(k) for k in K0]); print('K1',[str(k) for k in K1])
        Z=D['Z']; kap=D['kap']; hf=D['hfar']
        # zone bounds checked on each kink piece (linear => endpoint check on open pieces)
        def chk(f,lo,hi,pred,KK):
            pts=sorted({lo,hi}|{k for k in KK if lo<k<hi})
            for u,v in zip(pts,pts[1:]):
                c0,c1=lin_on(f,u,v)
                for t in (u,v): assert pred(t,c0+c1*t),(lo,hi,u,v,t)
        ia=Fr(1,a)
        chk(S.h0,Z['a'][0],p1,lambda x,y: y>=kap['a']*(p1-x),K0)
        chk(S.h0,p1,Z['a'][1],lambda x,y: y>=kap['a']*(x-p1),K0)
        chk(S.h0,Z['c'][0],p2,lambda x,y: y>=kap['c']*(p2-x),K0)
        chk(S.h0,p2,Z['c'][1],lambda x,y: y>=kap['c']*(x-p2),K0)
        chk(S.h1,Z['b'][0],q,lambda x,y: y>=kap['b']*(q-x),K1)
        chk(S.h1,q,Z['b'][1],lambda x,y: y>=kap['b']*(x-q),K1)
        chk(S.h1,Z['d'][0],ia,lambda x,y: y>=0,K1)
        for lo,hi in [(0,Z['a'][0]),(Z['a'][1],Z['c'][0]),(Z['c'][1],1)]:
            chk(S.h0,Fr(lo),Fr(hi),lambda x,y: y>=hf,K0)
        for lo,hi in [(0,Z['b'][0]),(Z['b'][1],Z['d'][0])]:
            chk(S.h1,Fr(lo),Fr(hi),lambda x,y: y>=hf,K1)
        aL,aR=Z['a'];bL,bR=Z['b'];cL,cR=Z['c'];dL=Z['d'][0]
        conds=[aR+aR<=ia, aR+bR<=ia, bR+bR<=ia, ia<cL+aL, ia<cL+bL, ia<dL+aL, ia<dL+bL,
               a*aR<cL, a*bR<cL, aR<=a*aL, aR<=a*bL, cR<=a*cL, cR<=a*dL, aR<=a*cL, aR<=a*dL,
               0<aL, aL<p1, p1<aR, aR<cL, cL<p2, p2<cR, cR<1, 0<bL, bL<q, q<bR, bR<dL, dL<ia, p1<=q, q<=p2]
        print('conds', all(conds), [i for i,c in enumerate(conds) if not c])
        c1=Fr(8,a*a)*(a*a-1); print('c1',c1,'hfar-c1 r',hf-c1*D['r'])
        # PD
        k=kap; lam=a-1
        M=[[k['a']/2+Fr(4,a*a), Fr(4,a*a)*lam, Fr(4,a*a)],[Fr(4,a*a)*lam, k['b']/2+Fr(4,a*a)*lam*lam, Fr(4,a*a)*lam],[Fr(4,a*a),Fr(4,a*a)*lam,k['c']/2]]
        m1=M[0][0]; m2=M[0][0]*M[1][1]-M[0][1]**2
        m3=(M[0][0]*(M[1][1]*M[2][2]-M[1][2]**2)-M[0][1]*(M[0][1]*M[2][2]-M[1][2]*M[0][2])+M[0][2]*(M[0][1]*M[1][2]-M[1][1]*M[0][2]))
        print('minors',m1,m2,m3,float(m3))
        # F*
        pts=sorted({Fr(0),ia}|{k for k in [p1,q,p2]+[ia-x for x in [p1,p2,q]]+[p1/a,p2/a] if 0<k<ia})
        tot=0
        for u,v in zip(pts,pts[1:]):
            c0,cc=lin_on(S.kOpt,u,v); tot+=c0*(v-u)+cc*(v*v-u*u)/2
        Fs=Fr(1,2*a*a)+tot/a**2
        print('F*',Fs, Fs==D['Fs'])
