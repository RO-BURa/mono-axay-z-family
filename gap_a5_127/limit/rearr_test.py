"""Does sorting G (nondecreasing) on [l/a, l] lower the reduced inner cost (end layer B re-optimised)?"""
import sys, numpy as np
a = int(sys.argv[1]); eps = 1 / a; lam = (a - 1) / a; D = 8*a**3 + 4*a*a - 2*a + 1; Fs = 4 / (a**3 * D)
l = 2 * eps * eps; rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
K = 64; n = 64 * 400; ds = l / n; s = (np.arange(n) + 0.5) * ds
def cost(g0c, g1c):
    g0 = np.repeat(g0c, n // K); g1 = np.repeat(g1c, n // K)
    g0[s < l / a] = -1; g1[s < l / a] = -1
    G = g0 / a + lam * g1; P = np.cumsum(G) * ds - G * ds / 2; sg = np.sign(P)
    A = np.cumsum(1 - G * sg) * ds - (1 - G * sg) * ds / 2
    base = np.sum(2 * (1 - G) * A) * ds + 4 / a**2 * np.sum(s * (g0 < 0)) * ds
    best = 1e9
    for B in np.linspace(0, 4 / (a * D) * max(1, 1), 41):
        Te = eps * eps - B / a
        t3 = 4 * np.sum(np.where((s >= l / a) & (s < Te), np.maximum(P, 0), 0)) * ds
        t4 = 4 * np.sum(np.where((s >= Te) & (s < eps * eps), np.maximum(-P, 0), 0)) * ds
        best = min(best, t3 + t4 + 4 * B * B / a)
    return (base + best) / Fs
worse = 0
for tr in range(300):
    mode = rng.integers(0, 3)
    if mode == 0:
        g0c = rng.choice([-1.0, 1.0], K); g1c = rng.choice([-1.0, 1.0], K)
    else:  # perturb a monotone profile
        k0, k1 = sorted(rng.integers(8, 40, 2)); g0c = np.where(np.arange(K) < k0, -1.0, 1.0); g1c = np.where(np.arange(K) < k1, -1.0, 1.0)
        flip = rng.random(K) < 0.08 * mode; g0c[flip] *= -1; flip = rng.random(K) < 0.08 * mode; g1c[flip] *= -1
    G = g0c / a + lam * g1c; o = np.argsort(G, kind="stable")
    c0 = cost(g0c, g1c); c1 = cost(g0c[o], g1c[o])
    if c1 > c0 + 1e-9: worse += 1; print("sorted worse:", round(c0, 4), round(c1, 4))
print("trials 300, sorted worse in", worse)
