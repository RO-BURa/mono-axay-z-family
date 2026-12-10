"""Explore J(r) (r free): (1) J of the decreasing rearrangement of g*'s r; (2) random r vs their decreasing
rearrangements; (3) local search for min J from random starts (structure of competitors)."""
import numpy as np, sys
from jform import J_of_r
from gstar import gstar, pieces
a = int(sys.argv[1]) if len(sys.argv) > 1 else 2
K = 1500
D, r, rho, q = gstar(a)
xm = (np.arange(K) + 0.5) / K
rv = np.array([float(next(v for (p0, p1, v) in pieces(r) if p0 <= x < p1)) for x in xm])
J0 = J_of_r(a, rv, K)[0]
print(f"a={a}: J(g*) = {J0:.7f}  (1/(aD) = {1/(a*D):.7f});  J(decreasing rearrangement of g*) = {J_of_r(a, np.sort(rv)[::-1], K)[0]:.7f}")
rng = np.random.default_rng(1); cnt = 0
for t in range(30):
    k = rng.integers(2, 8); bps = np.sort(rng.random(k)); vals = rng.random(k + 1)
    rr = vals[np.searchsorted(bps, xm)]
    j1, j2 = J_of_r(a, rr, K)[0], J_of_r(a, np.sort(rr)[::-1], K)[0]
    cnt += j2 <= j1 + 1e-9
print(f"random step profiles: decreasing rearrangement did not increase J in {cnt}/30 cases")
