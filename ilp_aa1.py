"""Exact minimum number of monochromatic ordered solutions of a x + a y = z in [1, n] (integer programming,
scipy HiGHS), compared with the conjectured optimal colouring (family_count.colouring)."""
import sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
from family_count import colouring

def ilp_min(a, n):
    sols = [(x, y, a * (x + y)) for x in range(1, n + 1) for y in range(x, n + 1) if a * (x + y) <= n]
    if not sols:
        return 0
    w = [2 if x != y else 1 for (x, y, z) in sols]
    nv = n + len(sols)
    cost = np.zeros(nv); cost[n:] = w
    A = lil_matrix((2 * len(sols) + 1, nv)); lo = []; hi = []; r = 0
    for t, (x, y, z) in enumerate(sols):
        vs = {}
        for v in (x, y, z): vs[v - 1] = vs.get(v - 1, 0) + 1
        for k, cnt in vs.items(): A[r, k] = -cnt
        A[r, n + t] = 1; lo.append(-2); hi.append(np.inf); r += 1
        for k, cnt in vs.items(): A[r, k] = cnt
        A[r, n + t] = 1; lo.append(1); hi.append(np.inf); r += 1
    A[r, 0] = 1; lo.append(0); hi.append(0)
    res = milp(cost, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=np.ones(nv),
               bounds=Bounds(0, 1), options=dict(time_limit=900))
    assert res.status == 0, res
    return round(res.fun)

def ordered_count(a, n, col):
    return sum(1 for x in range(1, n + 1) for y in range(1, n + 1)
               if a * (x + y) <= n and col[x] == col[y] == col[a * (x + y)])

if __name__ == "__main__":
    a = int(sys.argv[1])
    for n in map(int, sys.argv[2:]):
        col, D = colouring(a, n)
        mine = ordered_count(a, n, col)
        opt = ilp_min(a, n)
        print(f"a={a} n={n}: ILP minimum {opt}   conjectured colouring {mine}   n^2/(a^3 D) = {n*n/(a**3*D):.2f}", flush=True)
