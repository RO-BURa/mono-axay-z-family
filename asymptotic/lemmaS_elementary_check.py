"""Numerical check of the elementary (quantitative) proof of Lemma S.
For q on [0,X] (grid), with pairs restricted to [0,X/2]^2:
  E^h = M_R^2 - int_0^X (f^h)_+ ,  f^h(w) = 2 Red(I_w) - |I_w| ,  I_w = [max(0,w-X/2), min(w,X/2)]
  for K := 2 M_R - X/2 >= 0:   E^h = M_B^2 - Phi ,  Phi = int_0^{X/2} dist(P(t),[0,K]) dt ,  P(t) = 2Q(t) - t
  excursion lemma:  Phi <= 2M(h+d) - (h+d)^2 - 2hd ,  M = M_B, h = max(P-K)_+, d = max(-P)_+
  conclusion:  min(D_R, D_B) <= 4 sqrt(E^h) <= 4 sqrt(E)."""
import numpy as np
rng = np.random.default_rng(5)
X = 1.0; n = 2000; h_ = X / n; xi = (np.arange(n) + 0.5) * h_
half = xi < X / 2
worst = {"Eh<=E": 1e9, "Eh formula": 0.0, "EL": 1e9, "concl": 1e9}
for trial in range(400):
    kind = trial % 4
    if kind == 0:   # random blocks
        k = rng.integers(1, 8); bp = np.sort(rng.random(k)) * X; v = rng.integers(0, 2, k + 1); q = v[np.searchsorted(bp, xi)].astype(float)
    elif kind == 1: # threshold + defects
        c = rng.random() * X / 2; q = (xi < c).astype(float) if rng.random() < .5 else (xi >= c).astype(float)
        for _ in range(rng.integers(1, 4)):
            a0 = rng.random() * X; w = rng.random() * 0.05; sl = (xi > a0) & (xi < a0 + w); q[sl] = 1 - q[sl]
    elif kind == 2: # fractional
        k = rng.integers(1, 6); bp = np.sort(rng.random(k)) * X; v = rng.random(k + 1); q = v[np.searchsorted(bp, xi)]
    else:           # B-R-B and R-B-R patterns
        a1, a2 = np.sort(rng.random(2)) * X / 2; q = ((xi >= a1) & (xi < a2)).astype(float)
        if rng.random() < .5: q = 1 - q
    if q[half].sum() * h_ < X / 4:      # make K >= 0 by colour swap (E is symmetric)
        q = 1 - q
    RR = np.convolve(q, q) * h_; BB = np.convolve(1 - q, 1 - q) * h_
    E = np.minimum(RR, BB)[:n].sum() * h_
    qh = np.where(half, q, 0.0); bh = np.where(half, 1 - q, 0.0)
    RRh = np.convolve(qh, qh) * h_; BBh = np.convolve(bh, bh) * h_
    Eh = np.minimum(RRh, BBh)[:n].sum() * h_
    MR = q[half].sum() * h_; MB = X / 2 - MR; K = 2 * MR - X / 2
    Q = np.cumsum(q) * h_; P = 2 * Q[half] - xi[half] - h_ / 2 * 0   # P at grid points (approx)
    Phi = (np.maximum(P - K, 0) + np.maximum(-P, 0)).sum() * h_
    hh = max(0.0, (P - K).max()); dd = max(0.0, (-P).max()); M = MB
    EL = 2 * M * (hh + dd) - (hh + dd) ** 2 - 2 * hh * dd
    iMR = int(round(MR / h_)); iMB = int(round(MB / h_))
    DR = 2 * (MR - q[:iMR].sum() * h_); DB = 2 * q[:iMB].sum() * h_
    worst["Eh<=E"] = min(worst["Eh<=E"], E - Eh)
    worst["Eh formula"] = max(worst["Eh formula"], abs(Eh - (MB ** 2 - Phi)))
    worst["EL"] = min(worst["EL"], EL - Phi)
    worst["concl"] = min(worst["concl"], 4 * np.sqrt(max(Eh, 0)) - min(DR, DB))
print("min (E - E^h)                    =", f"{worst['Eh<=E']:+.2e}")
print("max |E^h - (M_B^2 - Phi)|         =", f"{worst['Eh formula']:.2e}   (grid error O(h)={h_})")
print("min (EL bound - Phi)             =", f"{worst['EL']:+.2e}")
print("min (4 sqrt(E^h) - min(D_R,D_B)) =", f"{worst['concl']:+.2e}")
