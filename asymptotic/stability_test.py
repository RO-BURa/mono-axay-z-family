"""Plausibility test of the weighted stability lemma for sum-separation (independent of a):
   q:[0,L]->[0,1],  cost(q) = int_0^L min(RR_q, BB_q),  W(q) = min_b min(W_red-first(b), W_blue-first(b)),
   W_rf(b) = int_0^{L/2} |q - 1[xi<b]| |xi - b| dxi   (deviations from a threshold, weighted by the distance;
   only the first half of the domain is counted -- near the far end red costs only quadratically).
   Claim to test: cost(q) >= c * W(q) for a universal c > 0."""
import numpy as np
L = 2.0; n = 800; h = L / n; xi = (np.arange(n) + 0.5) * h
def cost(q):
    RR = np.convolve(q, q) * h; BB = np.convolve(1 - q, 1 - q) * h
    return np.sum(np.minimum(RR, BB)[:n]) * h
bs = np.linspace(0, L, 401)
half = xi <= L / 2
def W(q):
    best = np.inf
    for b in bs:
        thr = (xi < b).astype(float)
        d = np.abs(xi - b) * half
        best = min(best, np.sum(np.abs(q - thr) * d) * h, np.sum(np.abs(q - (1 - thr)) * d) * h)
    return best
rng = np.random.default_rng(0); ratios = []
for t in range(300):
    kind = t % 5
    if kind == 0:   # random blocks
        k = rng.integers(1, 10); bp = np.sort(rng.random(k)) * L; v = rng.integers(0, 2, k + 1); q = v[np.searchsorted(bp, xi)].astype(float)
    elif kind == 1: # threshold + blobs
        b = rng.random() * L; q = (xi < b).astype(float)
        for _ in range(rng.integers(1, 4)):
            c = rng.random() * L; w = rng.random() * 0.1; sl = (xi > c) & (xi < c + w); q[sl] = 1 - q[sl]
    elif kind == 2: # fractional densities
        k = rng.integers(1, 6); bp = np.sort(rng.random(k)) * L; v = rng.random(k + 1); q = v[np.searchsorted(bp, xi)]
    elif kind == 3: # threshold with a mixed transition layer
        b = rng.random() * L; w = rng.random() * 0.3; q = np.clip((b + w / 2 - xi) / max(w, 1e-9), 0, 1)
    else:           # threshold + small fractional noise
        b = rng.random() * L; q = np.clip((xi < b).astype(float) + rng.normal(0, 0.1, n) * (rng.random(n) < 0.05), 0, 1)
    c, w = cost(q), W(q)
    if w > 1e-6: ratios.append((c / w, kind))
ratios.sort()
print("smallest cost/W ratios (ratio, kind):", [(round(r, 4), k) for r, k in ratios[:8]])
print("median ratio:", round(ratios[len(ratios)//2][0], 4), " count:", len(ratios))
# inspect zero-cost examples
rng = np.random.default_rng(0)
for t in range(300):
    kind = t % 5
    if kind == 0:
        k = rng.integers(1, 10); bp = np.sort(rng.random(k)) * L; v = rng.integers(0, 2, k + 1); q = v[np.searchsorted(bp, xi)].astype(float)
        c, w = cost(q), W(q)
        if c < 1e-9 and w > 1e-6:
            print("zero-cost example: breakpoints", np.round(bp, 3), "colours", v, " W =", round(w, 4))
    elif kind == 1:
        b = rng.random() * L; q = (xi < b).astype(float)
        for _ in range(rng.integers(1, 4)):
            c_ = rng.random() * L; w_ = rng.random() * 0.1
    elif kind == 2:
        k = rng.integers(1, 6); bp = np.sort(rng.random(k)) * L; v = rng.random(k + 1)
    elif kind == 3:
        b = rng.random() * L; w_ = rng.random() * 0.3
    else:
        b = rng.random() * L; rng.normal(0, 0.1, n); rng.random(n)
