"""Continuum local search for a x + b y = c z with all L residue classes free (values in [-1,1] per cell),
F = T + x^T Q x on the uniform grid u:m (Q from mono3.Eq.matrix, exact for cell-constant functions).
usage: python3 qsearch_gen.py a b c m starts target"""
import sys
import numpy as np
from fractions import Fraction as F
from mono3 import Eq
sys.setrecursionlimit(10000)

a, b, c, m, starts = map(int, sys.argv[1:6]); target = float(F(sys.argv[6]))
E = Eq(a, b, c)
P = [F(i, m) for i in range(m + 1)]
Q = E.matrix(P); T = float(E.T())
N = Q.shape[0]
rng = np.random.default_rng(0)
def descend(x, sweeps=300):
    Qx = Q @ x
    for _ in range(sweeps):
        ch = 0.0
        for i in rng.permutation(N):
            qii = Q[i, i]; lin = Qx[i] - qii * x[i]
            xi = np.clip(-lin / qii, -1, 1) if qii > 1e-18 else (-1.0 if lin > 0 else 1.0)
            d = xi - x[i]
            if d != 0: Qx += Q[:, i] * d; x[i] = xi; ch += abs(d)
        if ch < 1e-12: break
    return T + x @ Qx, x
best = None
for s in range(starts):
    x = rng.uniform(-1, 1, N) if s % 2 == 0 else np.sign(rng.uniform(-1, 1, N))
    v, x = descend(x)
    if best is None or v < best[0]: best = (v, x.copy())
    print(f"  start {s}: F = {v:.10e}  (F - F*)/F* = {(v - target) / target:+.3e}", flush=True)
v, x = best
print(f"{a}x+{b}y={c}z  m={m}: best F = {v:.10e}  target F* = {target:.10e}  ratio {v / target:.8f}")
for r in range(E.L):
    row = x[r * m:(r + 1) * m]
    jumps = [(i / m) for i in range(1, m) if abs(row[i] - row[i - 1]) > 1e-9]
    print(f"   class {r}: starts {row[0]:+.2f}, jumps at {[round(j, 5) for j in jumps][:8]}")
print("detail of the first cells (class: values on cells 0..6):")
for r in range(E.L):
    print("  ", r, np.round(x[r * m:r * m + 7], 3))
np.save(f"qbest_{a}{b}{c}_{m}.npy", x)
