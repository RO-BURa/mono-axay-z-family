"""Numerical check of the refined continuum Datskovsky bound:
   max over e:[0,1/2]->[-1,1] of J = int_0^{1/2} (1-|e|)|E|,  E(s) = int_s^{1/2} e,  E(0) = c
   claimed:  (1/2 + c)^2/8  if c <= 1/6,   c(1/2 - c)  if c >= 1/6     (D <= 4 J; c = 1/2 - R)."""
import numpy as np
K = 400; h = 0.5 / K; L = 2 * K                 # E grid step h/2, |E| <= 1/2
grid = np.arange(-L, L + 1) * (h / 2)
controls = [-1, -0.5, 0, 0.5, 1]
V = np.where(np.abs(grid) < 1e-12, 0.0, -np.inf)   # at s = 1/2: E = 0
for k in range(K):                                  # backward from s = 1/2 to s = 0: E(s) = E(s+h) + e h
    Vn = np.full_like(V, -np.inf)
    for e in controls:
        shift = int(round(e * 2))                   # E changes by e*h = shift * (h/2)
        prev = np.roll(V, shift)                    # value at E - e h
        if shift > 0: prev[:shift] = -np.inf
        elif shift < 0: prev[shift:] = -np.inf
        gain = (1 - abs(e)) * np.abs(grid) * h
        Vn = np.maximum(Vn, prev + gain)
    V = Vn
for c in (0.05, 0.1, 0.15, 1/6, 0.2, 0.26, 0.3, 0.4):
    i = int(round(c / (h / 2))) + L
    claim = (0.5 + c) ** 2 / 8 if c <= 1/6 else c * (0.5 - c)
    print(f"c={c:.4f}  DP max J = {V[i]:.6f}   claimed = {claim:.6f}")
