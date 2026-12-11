import sys; from fractions import Fraction as Fr
from j3exact import J, mk
from scipy.optimize import minimize
def f(A,x1,x2):
    a,e,D,Fs,G0=mk(A); E2=e*e
    x1=min(max(x1,e**3),E2); x2=min(max(x2,x1),E2)
    v,rho=J(A,Fr(x1).limit_denominator(10**18),Fr(x2).limit_denominator(10**18))
    pen=0.0
    if rho<0: pen+=1e3*float(-rho)
    if rho>E2/3: pen+=1e3*float(rho-E2/3)
    return float(v/Fs)+pen
for A in [int(x) for x in sys.argv[1:]]:
    a,e,D,Fs,G0=mk(A); E2=float(e*e); n=40; best=(9,0,0)
    for i in range(n+1):
        for j in range(i,n+1):
            x1=max(float(e**3),E2*i/n); x2=E2*j/n
            v=f(A,x1,x2)
            if v<best[0]: best=(v,x1,x2)
    res=minimize(lambda x:f(A,x[0]*E2,x[1]*E2),[best[1]/E2,best[2]/E2],method='Nelder-Mead',options={'xatol':1e-12,'fatol':1e-14,'maxiter':4000})
    print(A,"grid",best[0],"refined",res.fun,res.x, "g*",float(4*a/D/e**2),float((4*a+2)/D/e**2))
