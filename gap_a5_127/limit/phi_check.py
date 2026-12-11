"""Phi(inner on [0,Y]) = int 2(1-G)A + 4 int_0^{Y/a}|P|1[g0(at)=sigma] + 4 int_{Y/a}^{eps^2} P_+
   - (4/a) int_0^{eps-Y} (P(eps^2 - z/a) - Delta(z))_+ dz ,  Delta(z)=int_0^min(z,Y)(1-G).
Compare with min_B exact F (inner, ++ bulk, g0 end block B).   usage: a seed N"""
import sys
a_ = sys.argv[1]; seed = int(sys.argv[2]); N = int(sys.argv[3]); sys.argv = ['x', a_, '0']
exec(open('/mnt/project-files/axay-gap/landscape/stationary_search.py').read().split("rng = np.random")[0])
rng = np.random.default_rng(seed); Y = 2 * eps**2; K = 20; w = Y / K
n = 200000; ds = Y / n; s = (np.arange(n) + 0.5) * ds
def phi(g0c, g1c):
    g0 = np.repeat(g0c, n // K); g1 = np.repeat(g1c, n // K); G = g0 / a + lam * g1
    P = np.cumsum(G) * ds - G * ds / 2; sg = np.sign(P); wv = 1 - G * sg
    A = np.cumsum(wv) * ds - wv * ds / 2
    t1 = np.sum(2 * (1 - G) * A) * ds
    Pf = lambda t: np.interp(t, np.concatenate([[0], s]), np.concatenate([[0], P]))
    g0f = lambda x: g0[np.minimum((x / ds).astype(int), n - 1)]
    m = s < Y / a
    t2 = 4 * np.sum(np.abs(P[m]) * (g0f(a * s[m]) == sg[m])) * ds
    t3 = 4 * np.sum(np.maximum(P[(s >= Y / a) & (s < eps * eps)], 0)) * ds
    z = s[s < eps - Y] if eps - Y < Y else np.linspace(0, eps - Y, n)
    dz = z[1] - z[0]; Dl = np.interp(np.minimum(z, Y), np.concatenate([[0], s]), np.concatenate([[0], np.cumsum(1 - G) * ds]))
    t4 = -(4 / a) * np.sum(np.maximum(Pf(eps * eps - z / a) - Dl, 0)) * dz
    return (t1 + t2 + t3 + t4) / Fstar
def exact(g0c, g1c):
    bp = lambda c: ([k * w for k in range(1, K) if c[k] != c[k - 1]] + ([Y] if c[-1] < 0 else []), c[0])
    b1, s1 = bp(g1c); b0, s0 = bp(g0c)
    return min(Fval(Col(b1, s1, b0 + [eps - B], s0)) for B in np.concatenate([[1e-12], np.geomspace(0.02, 50, 60) / (a * D)])) / Fstar
for tr in range(N):
    k0, k1 = sorted(rng.integers(2, 12, 2))
    g0c = np.where(np.arange(K) < k0, -1.0, 1.0); g1c = np.where(np.arange(K) < k1, -1.0, 1.0)
    pf = rng.choice([0.0, 0.1, 0.3]); g0c[rng.random(K) < pf] *= -1; g1c[rng.random(K) < pf] *= -1
    print(f"Phi/F*={phi(g0c, g1c):.5f}  exact min_B F/F*={exact(g0c, g1c):.5f}")
