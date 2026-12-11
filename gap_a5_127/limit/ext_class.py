"""Extended class: initial + blocks. g1 = + on [0,z1], - on [z1,r], + on [r,eps];
head g0 = + on [0,z0], - on [z0,p], + on [p,q], - on [q,eps]; tail optimal (Fval).  Minimise F/F*
from random starts with z0,z1 >= 0.  usage: a starts"""
import sys
a_ = sys.argv[1]; NS = int(sys.argv[2]); sys.argv = ['x', a_, '0']
exec(open('/mnt/project-files/axay-gap/landscape/stationary_search.py').read().split("rng = np.random")[0])
from scipy.optimize import minimize
p = 4*a/D; q = (8*a*a+4*a-2)/D; r = (4*a+2)/D
def F(v):
    z0, z1, pp, qq, rr = np.clip(v, 0, eps)
    b0 = sorted([z0, pp, qq]); b1 = sorted([z1, rr])
    return Fval(Col(b1, 1.0, b0, 1.0))/Fstar
print("check g*:", F([0, 0, p, q, r]))
rng = np.random.default_rng(1); best = (9, None)
for i in range(NS):
    if i < NS//2:   # near g* with small initial blocks
        v0 = np.array([rng.uniform(0, p/a*3), rng.uniform(0, p/a*3), p*rng.uniform(.5,1.5), q*rng.uniform(.9,1.05), r*rng.uniform(.5,1.5)])
    else:
        v0 = np.sort(rng.uniform(0, eps, 5)); rng.shuffle(v0)
    res = minimize(F, v0, method="Nelder-Mead", options=dict(xatol=1e-9, fatol=1e-12, maxiter=4000))
    if res.fun < best[0]: best = (res.fun, res.x)
print(f"a={a}: best F/F* = {best[0]:.10f} at z0={best[1][0]:.3e} z1={best[1][1]:.3e} (p={p:.3e},q={q:.3e},r={r:.3e}) -> {np.round(best[1][2:],6)}")
