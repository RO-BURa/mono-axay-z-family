# Check: original Phi_Y (8.15) == rewritten form (A = s-|P|, min merge) on random relaxed G, Y = eps^2
import numpy as np
rng=np.random.default_rng(1)
def run(a,N=400000,trials=5):
    e=1/a; E2=e*e; Y=E2; G0=-(1-2/a); lam=(a-1)/a
    s=(np.arange(N)+0.5)*Y/N; ds=Y/N
    for t in range(trials):
        K=12; cuts=np.sort(rng.uniform(e**3,Y,K)); vals=rng.uniform(-1,1,(K+1,2))
        idx=np.searchsorted(cuts,s); g0=np.sign(vals[idx,0]); g1=np.sign(vals[idx,1])
        g0[s<e**3]=-1; g1[s<e**3]=-1
        G=g0/a+lam*g1
        P=np.cumsum(G)*ds-G*ds/2; sig=np.sign(P)
        A=np.cumsum(1-G*sig)*ds-(1-G*sig)*ds/2
        Pf=lambda x: np.interp(x,s,P)
        PY=P[-1]+G[-1]*ds/2
        # original
        t1=np.sum(2*(1-G)*A)*ds
        tt=s[s<Y/a]; t2=4*np.sum(np.abs(Pf(tt))*(np.interp(a*tt,s,g0)==np.sign(Pf(tt))))*ds  # same grid spacing ds
        t3m=(s>=Y/a)&(s<=E2); t3=4*np.sum(np.maximum(P[t3m],0))*ds
        z=(np.arange(N)+0.5)*(e-Y)/N; dz=(e-Y)/N
        Dl=np.where(z<=Y, z-Pf(np.minimum(z,Y)), Y-PY)
        t4=-(4/a)*np.sum(np.maximum(Pf(E2-z/a)-Dl,0))*dz
        orig=t1+t2+t3+t4
        # rewritten
        Pm=np.maximum(-P,0)
        T2=(4/a**2)*np.sum(s*(g0<0))*ds
        new=Y*Y-2*Y*PY+PY*abs(PY)-4*np.sum(Pm)*ds+T2
        smid=(s>=Y/a)&(s<=E2-Y/a); new+=4*np.sum(np.minimum(np.maximum(P[smid],0),Y-PY))*ds
        zz=s; new+=(4/a)*np.sum(np.minimum(np.maximum(Pf(E2-zz/a),0),zz-P))*ds
        print(a,t,orig,new,(orig-new)/max(abs(orig),1e-30))
for a in [5,9]: run(a)
