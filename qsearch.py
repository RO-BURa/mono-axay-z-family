"""Discretised continuum problem for a x + a y = z (cell width h = 1/(aM)):
F(g0, g1) = 1/(2a^2) + A(G,G) + 2B(G,g0),  G = g0/a + (a-1)g1/a on [0,1/a];  g0 on aM cells of [0,1], g1 on M cells.
Values in [-1,1] (local densities).  Coordinate descent with exact 1-D minimisation from random starts."""
import sys
import numpy as np

def frac_B(d, a):
    """area fraction of {tau - a*sigma >= d} in the unit square (sigma, tau)."""
    sig = (np.arange(4000) + 0.5) / 4000
    return float(np.mean(np.clip(1 - d - a * sig, 0, 1)))

def build(a, M):
    h = 1.0 / (a * M)
    nA, nB = M, a * M
    # A areas between g-cells i, j < M
    AA = np.zeros((M, M))
    for i in range(M):
        for j in range(M):
            k = i + j
            AA[i, j] = 1.0 if k + 2 <= M else (0.5 if k + 1 == M else 0.0)
    AA *= h * h
    # B areas: s-cell i < M, u-cell k < aM ; fraction of {tau - a sigma >= a i - k}
    cache = {}
    BB = np.zeros((M, a * M))
    for i in range(M):
        for k in range(a * M):
            d = a * i - k
            if d <= -a: f = 1.0
            elif d >= 1: f = 0.0
            else:
                if d not in cache: cache[d] = frac_B(d, a)
                f = cache[d]
            BB[i, k] = f
    BB *= h * h / a
    # variables x = [g0 (aM cells), g1 (M cells)];  G_i = g0_i/a + (a-1)/a g1_i  for i < M
    N = a * M + M
    Pm = np.zeros((M, N))
    for i in range(M):
        Pm[i, i] = 1.0 / a; Pm[i, a * M + i] = (a - 1.0) / a
    E0 = np.zeros((a * M, N)); E0[:, :a * M] = np.eye(a * M)
    Q = Pm.T @ AA @ Pm + (Pm.T @ BB @ E0 + E0.T @ BB.T @ Pm)
    Q = (Q + Q.T) / 2
    return Q, 1.0 / (2 * a * a)

def descend(Q, c0, x, sweeps=200):
    N = len(x)
    Qx = Q @ x
    for _ in range(sweeps):
        changed = 0.0
        for i in np.random.permutation(N):
            qii = Q[i, i]
            lin = Qx[i] - qii * x[i]          # F = ... + qii x_i^2 + 2 lin x_i
            if qii > 1e-18:
                xi = np.clip(-lin / qii, -1, 1)
            else:
                xi = -1.0 if lin > 0 else 1.0
            dx = xi - x[i]
            if dx != 0:
                Qx += Q[:, i] * dx; x[i] = xi; changed += abs(dx)
        if changed < 1e-12:
            break
    return c0 + x @ Qx, x

if __name__ == "__main__":
    a = int(sys.argv[1]); M = int(sys.argv[2]); starts = int(sys.argv[3])
    D = 8 * a**3 + 4 * a**2 - 2 * a + 1
    Q, c0 = build(a, M)
    target = 4.0 / (a**3 * D)
    rng = np.random.default_rng(0)
    # the conjectured g* on this grid
    h = 1.0 / (a * M)
    mid0 = (np.arange(a * M) + 0.5) * h; mid1 = (np.arange(M) + 0.5) * h
    p1, p2, q = 4 * a / D, (8 * a * a + 4 * a - 2) / D, (4 * a + 2) / D
    gs = np.concatenate([np.where((mid0 >= p1) & (mid0 < p2), 1.0, -1.0), np.where(mid1 >= q, 1.0, -1.0)])
    print(f"a={a} M={M} N={len(gs)}  F(g* on grid) = {c0 + gs @ Q @ gs:.9e}   conjectured F* = {target:.9e}")
    best = None
    for s in range(starts):
        x = rng.uniform(-1, 1, len(gs)) if s % 2 == 0 else np.sign(rng.uniform(-1, 1, len(gs)))
        val, x = descend(Q, c0, x)
        if best is None or val < best[0]:
            best = (val, x.copy())
        print(f"  start {s}: F = {val:.9e}  (F - F*)/F* = {(val - target) / target:+.3e}", flush=True)
    val, x = best
    frac = np.mean(np.abs(np.abs(x) - 1) > 1e-9)
    print(f"best F = {val:.9e}  ratio to F* = {val / target:.6f}  fraction of non-+-1 cells: {frac:.3f}")
    g0 = x[:a * M]; g1 = x[a * M:]
    def runs(v):
        out = []; cur = np.round(v[0], 3); st = 0
        for i in range(1, len(v)):
            if abs(v[i] - v[i - 1]) > 1e-9:
                out.append((st, i, cur)); st = i; cur = np.round(v[i], 3)
        out.append((st, len(v), cur)); return out
    print("g0 runs (cell index ranges, value):", [(s0 * h, s1 * h, vv) for s0, s1, vv in runs(g0)][:20])
    print("g1 runs:", [(s0 * h, s1 * h, vv) for s0, s1, vv in runs(g1)][:20])
