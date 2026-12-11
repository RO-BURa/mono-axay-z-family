import sys, itertools, numpy as np
M = int(sys.argv[1]); h = 1.0 / M
Am = np.zeros((M, M))
for i in range(M):
    Am[i, :M - 1 - i] = h * h; Am[i, M - 1 - i] = h * h / 2
def absint(p, q):
    return np.where(p * q >= 0, h * (np.abs(p) + np.abs(q)) / 2, h * (p * p + q * q) / (2 * np.abs(q - p) + 1e-300))
G = np.array(list(itertools.product([-1.0, 1.0], repeat=M))); G = G[G[:, 0] > 0]
Q = np.concatenate([np.zeros((len(G), 1)), np.cumsum(h * G, axis=1)], axis=1)
L = 0.5 + np.einsum('ni,ij,nj->n', G, Am, G) - 2 * absint(Q[:, :-1], Q[:, 1:]).sum(axis=1)
z = np.abs(L) < 1e-12
print(f"M={M}: {z.sum()} of {len(G)} patterns have L = 0; min L = {L.min():.2e}")
# describe: P never crosses zero? check sign of P on (0,1]
Pmin = Q[:, 1:].min(axis=1)
print("  zero-set patterns with P >= 0 everywhere:", int(np.sum(z & (Pmin >= -1e-15))), " with P < 0 somewhere:", int(np.sum(z & (Pmin < -1e-15))))
print("  patterns with P >= 0 everywhere but L > 0:", int(np.sum(~z & (Pmin >= -1e-15))))
# check identity guess: for P >= 0, L = P(1)^2/2 ?  print a few
for k in np.nonzero(~z & (Pmin >= -1e-15))[0][:5]:
    print("   L =", L[k], " P(1)^2/2 =", Q[k, -1] ** 2 / 2, ''.join('+' if g > 0 else '-' for g in G[k]))
print("  zero-set patterns with P < 0 somewhere:")
for k in np.nonzero(z & (Pmin < -1e-15))[0]:
    print("   ", ''.join('+' if g > 0 else '-' for g in G[k]))
