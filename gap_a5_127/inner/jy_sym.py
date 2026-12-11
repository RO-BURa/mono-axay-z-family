# Symbolic: y >= eps^2 case (coupling dropped). Minimize J_y over x1 exactly, compare with F*.
import sympy as sp
a,y,x1,c=sp.symbols('a y x1 c',positive=True)
e=1/a; G0=-(1-2/a); D=8*a**3+4*a**2-2*a+1; Fs=4/(a**3*D)
x2=(y-x1*(1+G0))/(1-G0)
P1=-x1; P2=P1+G0*(x2-x1)
intP=-x1**2/2+(P1+P2)/2*(x2-x1)+P2/2*(y-x2)
J=y**2+4*intP+(2/a)*(1+G0)*x1**2/2
J=sp.simplify(J)
print("J =",sp.factor(sp.expand(J)))
cx=sp.Poly(sp.expand(J),x1).all_coeffs(); print("coef x1^2:",sp.factor(cx[0]))
xs=sp.solve(sp.diff(J,x1),x1)[0]; Jmin=sp.simplify(J.subs(x1,xs))
print("x1* =",sp.factor(xs)); print("Jmin =",sp.factor(Jmin))
r=sp.factor(sp.simplify(Jmin.subs(y,c/a**2)/Fs)); print("Jmin/F* (y=c eps^2) =",r)
print("at c=1:",sp.factor(sp.simplify(r.subs(c,1)-1)))
# check x2<=y and x1>=y/a at optimum
print("x1*/y =",sp.factor(sp.simplify(xs/y)))
