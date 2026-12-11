"""Minimise reduced inner cost over monotone G: -1 on [0,x1], -(1-2/a) on [x1,x2], (1-2/a) on [x2,x3], +1 after; end layer B."""
import sys, numpy as np
from scipy.optimize import minimize
a = int(sys.argv[1]); eps = 1/a; lam = (a-1)/a; D = 8*a**3+4*a*a-2*a+1; Fs = 4/(a**3*D); l = 2*eps*eps
n = 400000; ds = l/n; s = (np.arange(n)+0.5)*ds
def cost(x):
    x1, x2, x3, B = x
    if not (l/a <= x1 <= x2 <= x3 <= l and 0 <= B): return 1e9
    G = np.where(s < x1, -1, np.where(s < x2, -(1-2/a), np.where(s < x3, 1-2/a, 1.0)))
    g0m = (s < x1) | ((s >= x2) & (s < x3))
    P = np.cumsum(G)*ds - G*ds/2; sg = np.sign(P); w = 1 - G*sg
    A = np.cumsum(w)*ds - w*ds/2; Te = eps*eps - B/a
    c = np.sum(2*(1-G)*A)*ds + 4/a**2*np.sum(s*g0m)*ds
    c += 4*np.sum(np.where((s >= l/a) & (s < Te), np.maximum(P, 0), 0))*ds
    c += 4*np.sum(np.where((s >= Te) & (s < eps*eps), np.maximum(-P, 0), 0))*ds + 4*B*B/a
    return c/Fs
p = 4*a/D; r = (4*a+2)/D
print("g* point:", cost([p, r, r, 1/(a*D)]))
best = None
for x0 in ([p, r, r, 1/(a*D)], [0.4*eps*eps, 0.6*eps*eps, 0.7*eps*eps, 0], [0.5*eps*eps, 0.5*eps*eps, 0.55*eps*eps, 2/(a*D)]):
    res = minimize(cost, x0, method="Nelder-Mead", options=dict(xatol=1e-12, fatol=1e-10, maxiter=4000))
    print(np.round(np.array(res.x)/np.array([p, r, r, 1/(a*D)]), 5), res.fun)
