"""ax + ay = z, pattern  class 0 (multiples of a): - + - at p1 < p2 ;  other classes: - + at q.
c(a) = lim M(n)/n^2 = F/4 with F from mono3.Eq(a, a, 1).F_step (exact rationals)."""
import sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import minimize
from mono3 import Eq

def Fval(E, a, p1, p2, q):
    pts = sorted(set([Fr(0), Fr(1), p1, p2, q]))
    vals = []
    for r in range(a):
        row = []
        for i in range(len(pts) - 1):
            mid = (pts[i] + pts[i + 1]) / 2
            if r == 0:
                v = -1 if mid < p1 else (1 if mid < p2 else -1)
            else:
                v = -1 if mid < q else 1
            row.append(Fr(v))
        vals.append(row)
    return E.F_step(pts, vals)

def cval(E, a, x):
    p1, p2, q = (Fr(v).limit_denominator(10**12) for v in x)
    if not (0 < p1 < p2 < 1 and 0 < q < 1):
        return 1.0
    return float(Fval(E, a, p1, p2, q)) / 4

if __name__ == "__main__":
    for a in map(int, sys.argv[1:]):
        E = Eq(a, a, 1)
        if a == 2:
            print("check a=2:", Fval(E, 2, Fr(8, 77), Fr(38, 77), Fr(10, 77)) / 4)
        if a == 3:
            print("check a=3:", Fval(E, 3, Fr(12, 247), Fr(82, 247), Fr(14, 247)) / 4)
        x0 = np.array([0.21 / a**2, 1.0 / a - 0.02 / a**2, 0.26 / a**2])
        best = None
        for scale in (1.0, 0.8, 1.2):
            r = minimize(lambda x: cval(E, a, x), x0 * np.array([scale, 1, scale]), method="Nelder-Mead",
                         options=dict(xatol=1e-11, fatol=1e-16, maxiter=4000))
            if best is None or r.fun < best.fun:
                best = r
        print(f"a={a}: c ~ {best.fun:.12e}  1/c ~ {1/best.fun:.4f}  p1,p2,q ~ {best.x}  a^2*(p1,q) ~ {best.x[[0,2]]*a*a}", flush=True)
