"""Exact count of monochromatic ordered solutions of a x + a y = z in [1, n]^3 for the conjectured
optimal colouring  D = 8a^3 + 4a^2 - 2a + 1:
  multiples of a: blue iff 4a n <= D x < (8a^2 + 4a - 2) n   (red elsewhere)
  non-multiples:  blue iff (4a + 2) n <= D x
Prints (count - n^2/(a^3 D)) / n, which should stay bounded."""
import sys
import numpy as np

def colouring(a, n):
    D = 8 * a**3 + 4 * a**2 - 2 * a + 1
    x = np.arange(n + 1, dtype=np.int64)
    mult = (x % a == 0)
    blue_m = (4 * a * n <= D * x) & (D * x < (8 * a * a + 4 * a - 2) * n)
    blue_o = ((4 * a + 2) * n <= D * x)
    return np.where(mult, blue_m, blue_o), D

def count(a, n, col):
    cnt = 0
    xs = np.arange(1, n + 1, dtype=np.int64)
    for y in range(1, n + 1):
        z = a * xs + a * y
        ok = z <= n
        if not ok.any():
            break
        zz = np.where(ok, z, 1)
        cnt += int(np.sum(ok & (col[xs] == col[y]) & (col[zz] == col[y])))
    return cnt

if __name__ == "__main__":
    for a in (1, 2, 3, 4, 5):
        D = 8 * a**3 + 4 * a**2 - 2 * a + 1
        for n in (2000 * a, 6000 * a, 20000 * a):
            col, _ = colouring(a, n)
            k = count(a, n, col)
            print(f"a={a} D={D} n={n:7d}  mono={k:10d}  n^2/(a^3 D)={n*n/(a**3*D):13.2f}  (mono - n^2/(a^3 D))/n = {(k - n*n/(a**3*D))/n:+.5f}", flush=True)
