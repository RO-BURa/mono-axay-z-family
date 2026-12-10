"""How much of Jh(g*) does the charging bound (*) capture?  (exact grid: breakpoints of g* on the grid)"""
import numpy as np
from charging import evaluate
for a in (2, 3, 4, 5, 6, 8):
    D = 8*a**3 + 4*a**2 - 2*a + 1
    m = max(1, int(np.ceil(400 / D * a)))          # grid step h = a/(D m): all breakpoints a*k/D on the grid
    n = D * m; h = a / n; xi = (np.arange(n) + 0.5) * h
    al, be, ga = a * 4*a*a/D, a * (4*a*a + 2*a)/D, a * (D - 1)/D
    mu = ((xi < al) | (xi >= ga)).astype(float); q = (xi < be).astype(float)
    Jh, rhs = evaluate(a, mu, q)
    print(f"a={a}: Jh(g*) = {Jh:.6e} (exact a/D = {a/D:.6e}),  (*) = {rhs:.6e},  ratio = {rhs/Jh:.4f},  ideal/(a/D) = {D/(4*a*a*(2*a+1)):.4f}")
