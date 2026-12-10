"""x + y = a z, all residue classes coloured alike: + - + - with breakpoints b1 < b2 < b3 (fractions of n).
c = lim #mono/n^2 = F/4 with F = mono3.Eq(1, 1, a).F_step."""
import sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import minimize
from mono3 import Eq

def Fval(E, a, b):
    pts = sorted(set([Fr(0), Fr(1)] + list(b)))
    row = []
    for i in range(len(pts) - 1):
        mid = (pts[i] + pts[i + 1]) / 2
        k = sum(1 for x in b if x < mid)
        row.append(Fr(1 if k % 2 == 0 else -1))
    return E.F_step(pts, [row] * E.L)

def cval(E, a, x):
    b = sorted(Fr(v).limit_denominator(10**9) for v in x)
    if not (0 < b[0] < b[1] < b[2] < 1): return 1.0
    return float(Fval(E, a, b)) / 4

if __name__ == "__main__":
  for a in map(int, sys.argv[1:]):
      E = Eq(1, 1, a)
      best = None
      for x0 in ([0.065, 0.176, 0.48], [0.025, 0.085, 0.33], [0.4 / a, 1.2 / a, 2.0 / a], [0.3 / a, 0.9 / a, 2.6 / a]):
          r = minimize(lambda x: cval(E, a, x), np.array(x0), method="Nelder-Mead",
                       options=dict(xatol=1e-10, fatol=1e-15, maxiter=3000))
          if best is None or r.fun < best.fun: best = r
      b = sorted(best.x)
      print(f"a={a}: c ~ {best.fun:.12e}  1/c ~ {1/best.fun:.5f}  breakpoints ~ {np.round(b, 8)}", flush=True)
