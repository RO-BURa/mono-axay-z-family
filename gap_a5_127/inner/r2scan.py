# Scan region R2: x1 < a*rho/(2a+1), with exact J (j3exact) ; report min J/F*
import sys; from fractions import Fraction as Fr
from j3exact import J, mk
for A in [int(x) for x in sys.argv[1:]]:
    a,e,D,Fs,G0=mk(A); E2=e*e; best=None; N=60
    for i in range(N+1):
        for j in range(N+1):
            x1=e**3+(E2-e**3)*Fr(i,N); x2=x1+(E2-x1)*Fr(j,N)
            m=x1-G0*(x2-x1); rho=E2-x2-m
            if rho<0 or rho>E2/3: continue
            if not x1<a*rho/(2*a+1): continue
            v,_=J(A,x1,x2); r=v/Fs
            if best is None or r<best[0]: best=(r,float(x1/E2),float(x2/E2),float(rho/E2))
    print(A, float(best[0]) if best else None, best[1:] if best else "")
