"""Leading-order (a -> infinity, length rescaled by 1/a) functional of the P-form:
   L(G) = 1/2 + int_0^1 G(s) P(1-s) ds - 2 int_0^1 |P(t)| dt,  P(t) = int_0^t G,  G in {-1,+1} piecewise constant on M cells.
Exact for piecewise constant G.  F = eps^2 * L + O(eps^4) heuristically (eps = 1/a).  Brute force over all 2^M, list the lowest.
usage: python3 limit_bf.py M
"""
import sys, itertools, numpy as np
M = int(sys.argv[1]); h = 1.0 / M
Am = np.zeros((M, M))
for i in range(M):
    Am[i, :M - 1 - i] = h * h; Am[i, M - 1 - i] = h * h / 2
def absint(p, q):
    return np.where(p * q >= 0, h * (np.abs(p) + np.abs(q)) / 2, h * (p * p + q * q) / (2 * np.abs(q - p) + 1e-300))
allG = np.array(list(itertools.product([-1.0, 1.0], repeat=M)))
allG = allG[allG[:, 0] > 0]          # G -> -G symmetry
Q = np.concatenate([np.zeros((len(allG), 1)), np.cumsum(h * allG, axis=1)], axis=1)
J = np.einsum('ni,ij,nj->n', allG, Am, allG)
T = absint(Q[:, :-1], Q[:, 1:]).sum(axis=1)
L = 0.5 + J - 2 * T
o = np.argsort(L)
for k in o[:12]:
    s = ''.join('+' if g > 0 else '-' for g in allG[k])
    print(f"L = {L[k]: .6f}  {s}")
print("count with L < 0.02:", int(np.sum(L < 0.02)), " min:", L[o[0]])
