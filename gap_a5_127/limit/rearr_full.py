"""Exact F (Col/Fval): random inner layer on [0,l] (no forced start), bulk ++, end g0-block B.
Compare with the nondecreasing rearrangement of G on [0,l]. usage: python3 rearr_full.py a seed"""
import sys
a_ = sys.argv[1]; seed = int(sys.argv[2]); sys.argv = ['x', a_, '0']
exec(open('/mnt/project-files/axay-gap/landscape/stationary_search.py').read().split("rng = np.random")[0])
rng = np.random.default_rng(seed); l = 2 * eps * eps; K = 24; w = l / K
def build(g0c, g1c, B):
    def bps(c):
        b = [k * w for k in range(1, K) if c[k] != c[k - 1]]
        if c[-1] < 0: b.append(l)
        return b, c[0]
    b1, s1 = bps(g1c); b0, s0 = bps(g0c)
    if s0 > 0 and not b0: b0 = []
    return Col(b1, s1, b0 + [eps - B], s0) if (len(b0) % 2 == 0) == (s0 > 0) else Col(b1, s1, b0 + [eps - B], s0)
def F(g0c, g1c):
    best = 1e18
    for B in np.linspace(0, 3, 13) / (a * D):
        try:
            c = build(g0c, g1c, B); best = min(best, Fval(c))
        except Exception as e:
            pass
    return best / Fstar
worse = 0; N = 60
for tr in range(N):
    k0, k1 = sorted(rng.integers(3, 14, 2))
    g0c = np.where(np.arange(K) < k0, -1.0, 1.0); g1c = np.where(np.arange(K) < k1, -1.0, 1.0)
    fl = rng.random(K) < 0.2; g0c[fl] *= -1; fl = rng.random(K) < 0.2; g1c[fl] *= -1
    G = g0c / a + lam * g1c; o = np.argsort(G, kind="stable")
    f0, f1 = F(g0c, g1c), F(g0c[o], g1c[o])
    if f1 > f0 + 1e-7: worse += 1; print("worse", round(f0, 4), round(f1, 4), g0c.astype(int), g1c.astype(int))
print(f"a={a} trials {N}, sorted worse in {worse}; last pair", round(f0,3), round(f1,3))
