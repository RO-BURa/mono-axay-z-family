"""k*(x) = P*(eps-x) + (1/a) int_{ax}^1 g0*  on the sub-layer [0, theta], theta = p/a = 4/D (exact, sympy),
and the margin k*(x) - (6+3/a) theta (sufficient for g1=g0=- on the sub-layer at a minimiser)."""
import sympy as sp
a, x = sp.symbols('a x', positive=True)
D = 8*a**3 + 4*a**2 - 2*a + 1; eps = 1/a; lam = (a-1)/a
p = 4*a/D; q = (8*a**2+4*a-2)/D; r = (4*a+2)/D; th = p/a
# G* pieces on [0,eps]: [0,p]: -1 ; [p,r]: 1/a-lam ; [r,q]: +1 ; [q,eps]: -1/a+lam
def Pst(t):  # valid for t in [q, eps]
    return -p + (1/a-lam)*(r-p) + (q-r) + (lam-1/a)*(t-q)
# g0* on [0,1]: head: - [0,p], + [p,q], - [q,eps]; tail on (eps,1]: -sign P*(y/a)
# zero t0 = eps^2(1-(2a+1)/D) < eps^2, so P* > 0 on (eps^2, eps]

t0 = eps**2*(1-(2*a+1)/D)
int_head_from = lambda y: -(p-y) + (q-p) - (eps-q)      # int_y^eps g0 for y<=p
int_tail = -(1 - eps)   # t0 < eps^2, so P*>0 on all of (eps^2, eps]: tail g0* = - on (eps,1]
k = Pst(eps - x) + (int_head_from(a*x) + int_tail)/a        # valid while eps-x >= q and a x <= p
k0 = sp.factor(sp.simplify(k.subs(x, 0))); print("k*(0) =", k0)
print("dk/dx =", sp.simplify(sp.diff(k, x)), " (valid for x < eps-q = 1/(aD))")
# for x in [1/(aD), theta]: eps-x in [r,q] where slope of P* is +1 -> dk/dx = -1 + 1 = 0
marg = sp.factor(sp.simplify(k0 - (6 + sp.Rational(3,1)/a)*th)); print("k*(0) - (6+3/a)theta =", marg)
for A in [3,4,5,10,63,127]: print(A, float(k0.subs(a,A)), float(th.subs(a,A)), float(marg.subs(a,A)))
