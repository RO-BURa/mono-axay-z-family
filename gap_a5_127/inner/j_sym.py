# Symbolic J on the 3-piece family, regime R1a (rho <= eps^3, z_c=a rho/(2a+1) <= x1)
import sympy as sp
a=sp.symbols('a',positive=True); x1,x2=sp.symbols('x1 x2',real=True)
e=1/a; E2=e**2; G0=-(1-2/a); D=8*a**3+4*a**2-2*a+1; Fs=4/(a**3*D)
m=x1+(-G0)*(x2-x1); rho=E2-x2-m
intPm=x1**2/2+(x1+m)/2*(x2-x1)+m**2/2
J=(E2-rho)**2-4*intPm+(2/a**2)*x1**2+4*a*rho**2/(2*a+1)
J=sp.expand(J)
H=sp.hessian(J,(x1,x2)); print("H11:",sp.factor(H[0,0]),"det:",sp.factor(H.det()))
sol=sp.solve([sp.diff(J,x1),sp.diff(J,x2)],[x1,x2],dict=True)[0]
print("x1*:",sp.factor(sol[x1]),"  g* p=4a/D")
print("x2*:",sp.factor(sol[x2]),"  g* r=(4a+2)/D")
Jm=sp.factor(sp.simplify(J.subs(sol))); print("Jmin:",Jm,"  Jmin/F*:",sp.simplify(Jm/Fs))
r=sp.factor(sp.simplify(rho.subs(sol))); print("rho*:",r, " rho*/eps^3:",sp.factor(sp.simplify(r*a**3)))
print("z_c<=x1 margin:",sp.factor(sp.simplify(sol[x1]-a*r/(2*a+1))))
