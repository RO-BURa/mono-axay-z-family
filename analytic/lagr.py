"""Lagrangian relaxation of the coupling r(s) = rho(s/a)/a + (1-1/a) q(s) for ax+ay=z (continuum, discretised).
L(r, rho; lam) = M(r,rho) - int lam r + int_0^{1/a} lam(a w) rho(w) dw + (1-1/a) int min(lam,0)     (q eliminated)
with r, rho FREE in [0,1].  Weak duality: min L <= M* for every lam.  If some lam gives min L = M*, the coupling
can be removed and the remaining (uncoupled, tilted) problem has the Datskovsky pairing structure.
Here: exact quadratic form on a grid containing all breakpoints of g*; local search (coordinate descent, exact
1-D minimisation) from many starts gives an UPPER bound on min L  -> falsifies tightness if it drops below M*."""
import numpy as np, sys
from fractions import Fraction as F

def setup(a, K):
    D = 8*a**3 + 4*a**2 - 2*a + 1
    # x-grid and w-grid: step 1/(a*D*m0) contains all breakpoints; use K cells of equal size on [0,1] for both
    xs = np.linspace(0, 1, K + 1); ws = np.linspace(0, 1, K + 1)
    lx = np.diff(xs); lw = np.diff(ws)
    # c_i = int_cell (1-s) ds
    c = lx * (1 - (xs[:-1] + xs[1:]) / 2)
    # A_ij = area{(s,t) in cell_i x cell_j : s+t<=1}  (cells of equal size h: depends on i+j)
    h = 1.0 / K
    A = np.zeros((K, K))
    for i in range(K):
        for j in range(K):
            # s in [i h,(i+1)h], t in [j h,(j+1)h]; s+t <= 1 <=> (i+j) h + u + v <= 1, u,v in [0,h]
            m = i + j
            if (m + 2) * h <= 1 + 1e-15: A[i, j] = h * h
            elif m * h >= 1 - 1e-15: A[i, j] = 0
            else:
                d = 1 - m * h                      # u+v <= d with d in (0, 2h)
                A[i, j] = d * d / 2 if d <= h else h * h - (2 * h - d) ** 2 / 2
    # B_ji = int_{w in cell_j} int_{s in cell_i} 1[s<w]
    B = np.zeros((K, K))
    for j in range(K):
        for i in range(K):
            if i < j: B[j, i] = h * h
            elif i == j: B[j, i] = h * h / 2
    W = lw * (ws[:-1] + ws[1:]) / 2
    return D, xs, ws, c, A, B, W, h
def M_val(r, rho, c, A, B, W):
    return 0.5 - 2 * c @ r + r @ A @ r - W @ rho + 2 * rho @ B @ r
def gstar_grid(a, K, xs, ws):
    D = 8*a**3 + 4*a**2 - 2*a + 1
    al, be, ga = 4*a*a/D, (4*a*a + 2*a)/D, (D - 1)/D
    xm = (xs[:-1] + xs[1:]) / 2; wm = (ws[:-1] + ws[1:]) / 2
    r = np.where(xm < al, 1, np.where(xm < be, 1 - 1/a, np.where(xm < ga, 0, 1/a))).astype(float)
    rho = np.where((wm < al/a) | (wm > ga/a), 1.0, 0.0)
    q = np.where(xm < be, 1.0, 0.0)
    return r, rho, q
def Lam_grid(a, K, xs, r, rho):
    """Lam(s) = R(1-s) + P(1) - P(s) - (1-s) at the grid points, then cell integrals of lam = 2 Lam"""
    h = 1.0 / K
    R = np.concatenate([[0], np.cumsum(r) * h]); P = np.concatenate([[0], np.cumsum(rho) * h])
    Lp = R[::-1] + P[-1] - P - (1 - xs)          # Lam at grid points (R(1-s) uses reversed grid)
    lam_int = h * (Lp[:-1] + Lp[1:])              # int_cell 2 Lam  (trapezoid exact: Lam piecewise linear on grid)
    return Lp, lam_int
def L_val(r, rho, lam_int, lamhat_int, cq, c, A, B, W):
    return M_val(r, rho, c, A, B, W) - lam_int @ r + lamhat_int @ rho + cq
def descend(r, rho, lam_int, lamhat_int, c, A, B, W, iters=200):
    K = len(r); A2 = A + A.T
    for it in range(iters):
        changed = 0.0
        for i in np.random.permutation(K):
            g = -2 * c[i] + A2[i] @ r - A2[i, i] * r[i] + 2 * B[:, i] @ rho - lam_int[i]   # dL/dr_i without self term
            aii = A[i, i]
            if aii > 1e-18:
                new = min(1.0, max(0.0, -g / (2 * aii)))
            else:
                new = 1.0 if g < 0 else 0.0
            changed = max(changed, abs(new - r[i])); r[i] = new
        for j in np.random.permutation(K):
            g = -W[j] + 2 * B[j] @ r + lamhat_int[j]
            new = 1.0 if g < 0 else 0.0
            changed = max(changed, abs(new - rho[j])); rho[j] = new
        if changed < 1e-12: break
    return r, rho
if __name__ == "__main__":
    a = int(sys.argv[1]); K = int(sys.argv[2]); starts = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    D, xs, ws, c, A, B, W, h = setup(a, K)
    r0, rho0, q0 = gstar_grid(a, K, xs, ws)
    Ms = 1 / (a * D)
    print(f"a={a} K={K}: M(g*) on grid = {M_val(r0, rho0, c, A, B, W):.10f}   1/(aD) = {Ms:.10f}")
    Lp, lam_int = Lam_grid(a, K, xs, r0, rho0)
    # lam = 2 Lam ; lamhat_j = int_{cell j} lam(a w) dw  for w <= 1/a
    lam_fun = lambda x: np.interp(x, xs, 2 * Lp)
    wm_fine = lambda j: np.linspace(ws[j], ws[j + 1], 41)
    lamhat_int = np.array([np.trapezoid(lam_fun(a * wm_fine(j)) * (a * wm_fine(j) <= 1), wm_fine(j)) for j in range(K)])
    lam_cells = lam_int / h
    cq = (1 - 1/a) * np.sum(np.minimum(lam_int, 0))       # q = 1 where lam < 0 (cellwise, lam ~ const sign)
    print(f"  L(g*) = {L_val(r0, rho0, lam_int, lamhat_int, cq, c, A, B, W) + (1-1/a)*(lam_int @ q0) - cq:.10f}  (= M* by construction)")
    np.random.seed(0); best = (1e9, None)
    for st in range(starts):
        if st == 0: r, rho = r0.copy(), rho0.copy()
        elif st % 2: r, rho = np.random.rand(K), (np.random.rand(K) < 0.5).astype(float)
        else:
            r = np.clip(r0 + 0.3 * np.random.randn(K), 0, 1); rho = rho0.copy(); flip = np.random.rand(K) < 0.1; rho[flip] = 1 - rho[flip]
        r, rho = descend(r, rho, lam_int, lamhat_int, c, A, B, W)
        v = L_val(r, rho, lam_int, lamhat_int, cq, c, A, B, W)
        if v < best[0]: best = (v, (r.copy(), rho.copy()))
    print(f"  min over FREE (uncoupled) r,rho found by local search: {best[0]:.10f}   vs M* = {Ms:.10f}   gap = {Ms - best[0]:+.3e}")
    np.save(f"lagr_best_a{a}.npy", np.concatenate(best[1]))
