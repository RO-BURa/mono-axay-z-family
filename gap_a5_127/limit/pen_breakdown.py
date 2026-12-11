"""Penalty form: F = int_0^{eps/2}[pen1+pen2] ds + R  (exact, from HJB value function of L).
usage: python3 pen_breakdown.py a"""
import sys
exec(open('/mnt/project-files/axay-gap/limit/check_decomp.py').read().split("for t in range(4)")[0])
def pens(c):
    G=lambda s: val(c.h0,s)/a+lam*val(c.g1,s)
    sg=lambda s: np.sign(c.P(s))
    w1=lambda s: 2*(eps-2*s-abs(c.P(eps-s)-c.P(s)))
    m=lambda s: min(abs(c.P(s)),max(abs(c.P(s))-sg(s)*c.P(eps-s),0))
    pts=sorted(set([0,eps/2]+[x for x in c.Gx if x<eps/2]+[eps-x for x in c.Gx if x>eps/2]+[x/a for x in c.Ix if x/a<eps/2]))
    I=lambda f: sum(quad(f,u,v,limit=200)[0] for u,v in zip(pts,pts[1:]))
    p1g0=I(lambda s: w1(s)*(1-val(c.h0,s)*sg(s))/a)
    p1g1=I(lambda s: w1(s)*lam*(1-val(c.g1,s)*sg(s)))
    p2g0=I(lambda s: 4*m(s)*(1+val(c.h0,eps-s)*sg(s))/a)
    p2g1=I(lambda s: 4*m(s)*lam*(1+val(c.g1,eps-s)*sg(s)))
    return p1g0,p1g1,p2g0,p2g1
for t in range(3):
    c = Col(np.sort(rng.random(rng.integers(1, 6)) * eps), -1.0, np.sort(rng.random(rng.integers(0, 6)) * eps), rng.choice([-1.0, 1.0]))
    Le,R=parts(c); ps=pens(c); print(f"L/F*={Le/Fstar:.5f} sum pens/F*={sum(ps)/Fstar:.5f}")
p = 4 * a / D; q = (8 * a * a + 4 * a - 2) / D; r = (4 * a + 2) / D
c = Col([r], -1.0, [p, q], -1.0); Le,R=parts(c); ps=pens(c)
print("g*: L/F*=%.5f R/F*=%.5f  pen1(g0,g1), pen2(g0,g1) /F*:"%(Le/Fstar,R/Fstar),[round(x/Fstar,5) for x in ps])
