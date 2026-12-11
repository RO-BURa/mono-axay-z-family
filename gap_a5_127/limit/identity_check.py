# Check exact identity L(G) = int_0^{1/2} [pen1 + pen2] ds for random +-1 step G (exact piecewise via fine quad)
import numpy as np
rng=np.random.default_rng(1)
def Lval(G,n):  # G: array of n cell values on [0,1], cells width 1/n; use fine sampling
    K=400; t=(np.arange(n*K)+0.5)/(n*K); g=np.repeat(G,K); dt=1/(n*K)
    P=np.cumsum(g)*dt - g*dt/2
    Pr=P[::-1]                         # P(1-s)
    L=0.5+np.sum(g*Pr)*dt-2*np.sum(np.abs(P))*dt
    half=t<0.5; s=t[half]; u=P[half]; v=Pr[half]; Gs=g[half]; G1s=g[::-1][half]
    sg=np.sign(u)
    pen1=4*(1-2*s-np.abs(v-u))*(Gs*sg==-1)
    pen2=8*np.minimum(np.abs(u),np.maximum(np.abs(u)-sg*v,0))*(G1s*sg==1)
    return L, np.sum(pen1+pen2)*dt
for trial in range(8):
    n=int(rng.integers(3,30)); G=rng.choice([-1,1],n)
    if trial<2: G=np.ones(n); G[n//2+1:]=rng.choice([-1,1],n-n//2-1)
    L,I=Lval(G,n); print(n,"L=%.5f  identity=%.5f"%(L,I))

print("general |G|<=1 version")
def Lgen(G,n):
    K=400; t=(np.arange(n*K)+0.5)/(n*K); g=np.repeat(G,K); dt=1/(n*K)
    P=np.cumsum(g)*dt - g*dt/2; Pr=P[::-1]
    L=0.5+np.sum(g*Pr)*dt-2*np.sum(np.abs(P))*dt
    half=t<0.5; s=t[half]; u=P[half]; v=Pr[half]; Gs=g[half]; G1s=g[::-1][half]; sg=np.sign(u)
    pen1=2*(1-2*s-np.abs(v-u))*(1-Gs*sg)
    pen2=4*np.minimum(np.abs(u),np.maximum(np.abs(u)-sg*v,0))*(1+G1s*sg)
    return L,np.sum(pen1+pen2)*dt
for trial in range(5):
    n=int(rng.integers(3,25)); a=int(rng.integers(3,9))
    G=rng.choice([-1,1],n)/a+(a-1)/a*rng.choice([-1,1],n)
    print(n,a,"L=%.5f identity=%.5f"%Lgen(G,n))
