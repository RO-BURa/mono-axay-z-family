"""Grid scan of the monotone family (x1<=x2<=x3, B) over wide ranges, all regimes, exact-ish integration."""
import sys, numpy as np
a = int(sys.argv[1]); eps = 1/a; lam = (a-1)/a; D = 8*a**3+4*a*a-2*a+1; Fs = 4/(a**3*D); l = 2*eps*eps
n = 40000; ds = l/n; s = (np.arange(n)+0.5)*ds
def cost(x1, x2, x3, B):
    G = np.where(s < x1, -1, np.where(s < x2, -(1-2/a), np.where(s < x3, 1-2/a, 1.0)))
    g0m = (s < x1) | ((s >= x2) & (s < x3))
    P = np.cumsum(G)*ds - G*ds/2; sg = np.sign(P); w = 1 - G*sg
    A = np.cumsum(w)*ds - w*ds/2; Te = eps*eps - B/a
    # nonlocal T2 exactly: 4 int_0^{l/a} |P(t)| 1[g0(at)=sigma(t)]
    m = s < l/a; idx = np.minimum((a*s[m]/ds).astype(int), n-1); g0v = np.where(g0m[idx], -1, 1)
    c = np.sum(2*(1-G)*A)*ds + 4*np.sum(np.abs(P[m])*(g0v == sg[m]))*ds
    c += 4*np.sum(np.where((s >= l/a) & (s < Te), np.maximum(P, 0), 0))*ds
    c += 4*np.sum(np.where((s >= Te) & (s < eps*eps), np.maximum(-P, 0), 0))*ds + 4*B*B/a
    return c/Fs
best = (1e9,)
grid = np.linspace(0, 1.5*eps*eps, 31)
for x1 in grid:
    for x2 in grid[grid >= x1]:
        for x3 in grid[grid >= x2][:8]:
            for B in (0, 1/(a*D), 3/(a*D)):
                v = cost(x1, x2, x3, B)
                if v < best[0]: best = (v, x1, x2, x3, B)
p = 4*a/D; r = (4*a+2)/D
print(f"a={a} coarse best {best[0]:.4f} at x/eps^2 = {np.round(np.array(best[1:4])*a*a,3)}, g*: x1={p*a*a:.3f} x2={r*a*a:.3f}")
