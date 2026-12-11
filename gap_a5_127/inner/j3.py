# Reduced inner functional J for Y = eps^2 (y <= eps^2), 3-piece monotone G: -1 on [0,x1], G0 on [x1,x2], +1 on [x2,eps^2]
import numpy as np, sys
def setup(a):
    e=1/a; D=8*a**3+4*a**2-2*a+1; Fs=4/(a**3*D); G0=-(1-2/a); return e,D,Fs,G0
def J(a,x1,x2,N=200000):
    e,D,Fs,G0=setup(a); E2=e*e
    z=(np.arange(N)+0.5)*E2/N; dz=E2/N
    G=np.where(z<x1,-1.0,np.where(z<x2,G0,1.0))
    P=np.cumsum(G)*dz-G*dz/2
    rho=-x1+G0*(x2-x1)+(E2-x2)
    B=(E2-rho)**2
    Pm=np.maximum(-P,0); Pp=np.maximum(P,0)
    mid=((z>=e**3)&(z<=E2-e**3))
    h=-4*Pm+4*mid*np.minimum(Pp,E2-rho)+(4/a)*np.minimum(np.maximum(rho-z/a,0),z-P)
    T2=(2/a)*np.sum(z*np.maximum(G0-G,0))*dz
    return B+np.sum(h)*dz+T2, rho
if __name__=="__main__":
    for a in [5,10,20,63]:
        e,D,Fs,G0=setup(a); p=4*a/D; r=(4*a+2)/D
        v,rho=J(a,p,r); print(a,"g*:",v/Fs,rho/e**2)
        best=(9,None)
        for x1 in np.linspace(e**3,0.9*e*e,90):
            for x2 in np.linspace(x1,e*e,90):
                v,rho=J(a,x1,x2,20000)
                if rho<0 or rho>e*e/3: continue
                if v/Fs<best[0]: best=(v/Fs,(x1/e**2,x2/e**2,rho/e**2))
        print("  grid min",best, "g* pts",p/e**2,r/e**2)
