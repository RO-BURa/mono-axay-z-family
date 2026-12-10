"""Hard but AGGREGATED coupling: for blocks B of the x-range,  int_B rho(s/a)/a ds <= int_B r <= that + (1-1/a)|B|.
With r, rho otherwise free, minimise M (quadratic) by SLSQP from many starts.  Values below M* = 1/(aD) prove that
the aggregated relaxation is NOT tight (falsification test)."""
import numpy as np, sys
from scipy.optimize import minimize
from lagr import setup, M_val, gstar_grid
a = int(sys.argv[1]); K = int(sys.argv[2]); bs = int(sys.argv[3]); starts = int(sys.argv[4]) if len(sys.argv) > 4 else 20
D, xs, ws, c, A, B, W, h = setup(a, K)
Ms = 1 / (a * D)
r0, rho0, q0 = gstar_grid(a, K, xs, ws)
print(f"a={a}, K={K}, block = {bs} x-cells; M(g*) = {M_val(r0, rho0, c, A, B, W):.8f}  M* = {Ms:.8f}")
# coupling map: x-cell i (s in [i h,(i+1)h]) <-> w in [i h/a, (i+1) h/a]; w-cells have size h, so x-cells a*j..a*j+a-1 <-> w-cell j
pass
nb = K // bs
cons = []
for bidx in range(nb):
    xi = np.arange(bidx * bs, (bidx + 1) * bs)
    # int_B rho(s/a)/a ds = sum over x-cells in B of rho_{floor(i/a)} * h / a
    def lo(v, xi=xi):
        r, rho = v[:K], v[K:]
        return np.sum(r[xi]) * h - np.sum(rho[xi // a]) * h / a
    def hi(v, xi=xi):
        r, rho = v[:K], v[K:]
        return np.sum(rho[xi // a]) * h / a + (1 - 1/a) * len(xi) * h - np.sum(r[xi]) * h
    cons += [dict(type='ineq', fun=lo), dict(type='ineq', fun=hi)]
f = lambda v: M_val(v[:K], v[K:], c, A, B, W)
def grad(v):
    r, rho = v[:K], v[K:]
    gr = -2 * c + (A + A.T) @ r + 2 * B.T @ rho
    gp = -W + 2 * B @ r
    return np.concatenate([gr, gp])
rng = np.random.default_rng(0); best = 1e9
for st in range(starts):
    v0 = np.concatenate([r0, rho0]) if st == 0 else (np.concatenate([np.clip(r0 + 0.3 * rng.standard_normal(K), 0, 1), np.clip(rho0 + 0.3 * rng.standard_normal(K), 0, 1)]) if st % 2 else rng.random(2 * K))
    res = minimize(f, v0, jac=grad, bounds=[(0, 1)] * (2 * K), constraints=cons, method='SLSQP', options=dict(maxiter=500, ftol=1e-13))
    viol = min(0, min(cc['fun'](res.x) for cc in cons))
    if viol > -1e-9 and res.fun < best: best = res.fun
print(f"  best M found under aggregated coupling: {best:.8f}   M* - best = {Ms - best:+.3e}  ->  {'NOT tight' if best < Ms - 1e-7 else 'no counterexample found'}")
