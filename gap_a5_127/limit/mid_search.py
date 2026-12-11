"""Medium case: last zero y >= CY*eps^2 (usage adds CY). Far case: colourings whose P has its last zero y > eps/2 (normalised P(eps) >= 0 by symmetry).
Minimise exact F/F* over random breakpoint configurations with a penalty forcing y > eps/2.
usage: a starts nb"""
import sys
a_, NS, NB, CY = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]); sys.argv = ["x", a_, "0"]
exec(open('/mnt/project-files/axay-gap/landscape/stationary_search.py').read().split("rng = np.random")[0])
from scipy.optimize import minimize
def lastzero(c):
    y = 0.0
    for i in range(len(c.Gs)):
        u, v = c.Gx[i], c.Gx[i+1]; p0, p1 = c.Pc[i], c.Pc[i+1]
        if p0 == 0: y = max(y, u)
        if p0*p1 < 0: y = max(y, u + (-p0/c.Gs[i]))
    if c.Pc[-1] == 0: y = eps
    return y
def obj(v, n1, s1, s0):
    x = eps/(1+np.exp(-v)); c = Col(np.sort(x[:n1]), s1, np.sort(x[n1:]), s0)
    f = Fval(c)/Fstar; y = lastzero(c)
    return f + 1e4*max(0, CY*eps*eps - y)/eps**2, f, y
rng = np.random.default_rng(3); best = (1e18,)
for i in range(NS):
    n1 = rng.integers(1, NB+1); n0 = rng.integers(1, NB+1); s1 = rng.choice([-1.0, 1.0]); s0 = rng.choice([-1.0, 1.0])
    v0 = rng.normal(0, 1.5, n1+n0)
    res = minimize(lambda v: obj(v, n1, s1, s0)[0], v0, method="Nelder-Mead", options=dict(maxiter=3000, xatol=1e-8, fatol=1e-10))
    tot, f, y = obj(res.x, n1, s1, s0)
    if tot < best[0]: best = (tot, f, y, n1, n0, s1, s0, np.round(eps/(1+np.exp(-res.x)), 5))
print(f"a={a}: y>=CY eps^2 best F/F* = {best[1]:.3f}, last zero y/eps^2 = {best[2]/eps/eps:.3f}, config {best[3:]}")
