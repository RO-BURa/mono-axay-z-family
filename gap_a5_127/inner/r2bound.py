# R2 rigorous bound: J >= Jy(x1; y=z0) with z0=eps^2-rho, x1 <= a rho/(2a+1); Jy convex in x1.
from fractions import Fraction as Fr
bad=[]; out={}
for A in range(4,128):
    a=Fr(A); e=1/a; E2=e*e; D=8*a**3+4*a**2-2*a+1; Fs=Fr(4)/(a**3*D)
    c2=2*(a+1)*(2*a-1)/(a**2*(a-1)); k=(a+1)*(2*a-1)
    def lb(rho):
        z0=E2-rho; xs=a**2*z0/k; xb=a*rho/(2*a+1)
        return z0**2/k + (c2*(xs-xb)**2 if xs>xb else 0)
    # lb is a convex-ish quadratic in rho on [0,E2/3]; check on fine grid plus endpoints, then exact min of quadratic
    rho=__import__('sympy').symbols('rho')
    import sympy as sp
    z0=E2-rho; expr=z0**2/k + c2*(a**2*z0/k - a*rho/(2*a+1))**2
    crit=sp.solve(sp.diff(expr,rho),rho)
    cands=[Fr(0),E2/3]+[Fr(str(c)) for c in crit if 0<=c<=E2/3]
    # need xs>xb on [0,E2/3]: check at E2/3 (xs decreasing, xb increasing)
    ok_order = a**2*(E2-E2/3)/k > a*(E2/3)/(2*a+1)
    m=min(Fr(str(sp.nsimplify(expr.subs(rho,sp.Rational(c.numerator,c.denominator))))) for c in cands)
    out[A]=(float(m/Fs),ok_order)
    if not(m>Fs and ok_order): bad.append(A)
print({k:out[k] for k in (4,5,6,10,63,127)}); print("fail:",bad)
