"""Exact reduced cost on the monotone class (regime: P<0 until tau0 > x3, tau0 < Te), sympy."""
import sympy as sp
a = sp.Symbol('a', positive=True)
x1, x2, x3, B, s = sp.symbols('x1 x2 x3 B s', positive=True)
eps = 1/a; l = 2/a**2; k = 1 - 2/a
G = [(0, x1, -1), (x1, x2, -k), (x2, x3, k)]
# P on pieces
P1 = -s; Px1 = -x1; P2 = Px1 - k*(s-x1); Px2 = P2.subs(s, x2); P3 = Px2 + k*(s-x2); Px3 = P3.subs(s, x3); P4 = Px3 + (s-x3)
tau0 = sp.solve(sp.Eq(P4, 0), s)[0]
# A(s)=int(1-G sigma), sigma=- before tau0: w = 1+G ; after: w = 1-G
w = {0: 0, 1: 1-k, 2: 1+k}   # 1+G for G=-1,-k,k
Ax1 = 0; A2 = (1-k)*(s-x1); Ax2 = A2.subs(s, x2); A3 = Ax2 + (1+k)*(s-x2); Ax3 = A3.subs(s, x3)
A4 = Ax3 + 2*(s-x3)          # G=+1, sigma=- : w = 2, until tau0; afterwards w=0
# t1 = int 2(1-G)A : (1-G)=0 for G=+1
t1 = sp.integrate(2*(1+k)*A2, (s, x1, x2)) + sp.integrate(2*(1-k)*A3, (s, x2, x3))
t2 = 4/a**2*(x1**2/2 + (x3**2 - x2**2)/2)
Te = eps**2 - B/a
t3 = 4*sp.integrate(P4, (s, tau0, Te))
t4 = 4*B**2/a        # P>0 on [Te, eps^2] so P_- = 0 there
Ftot = sp.simplify(t1 + t2 + t3 + t4)
D = 8*a**3 + 4*a**2 - 2*a + 1; Fs = 4/(a**3*D)
gs = {x1: 4*a/D, x2: (4*a+2)/D, x3: (4*a+2)/D, B: 1/(a*D)}
print("F(g*)/F* =", sp.simplify(Ftot.subs(gs)/Fs))
grad = [sp.simplify(sp.diff(Ftot, v).subs(gs)) for v in (x1, x2, x3, B)]
print("grad at g*:", grad)
H = sp.hessian(Ftot, (x1, x2, x3, B))
print("Hessian (a-poly):"); sp.pprint(sp.simplify(H))
import pickle; pickle.dump(Ftot, open('/tmp/Fmono.pkl', 'wb'))
