"""Exact-F tests: (i) g1 := + on [l, eps];  (ii) then g0 on [l, eps] := end block (best B).  usage: a seed N"""
import sys
a_ = sys.argv[1]; seed = int(sys.argv[2]); N = int(sys.argv[3]); sys.argv = ['x', a_, '0']
exec(open('/mnt/project-files/axay-gap/landscape/stationary_search.py').read().split("rng = np.random")[0])
rng = np.random.default_rng(seed); l = 2 * eps**2
edges = np.unique(np.concatenate([np.linspace(0, l, 17), np.linspace(l, eps, 13)])); m = len(edges) - 1
inb = edges[:-1] >= l - 1e-15
def col(g0c, g1c, endB=0.0):
    bp = lambda c: ([edges[k] for k in range(1, m) if c[k] != c[k-1]], c[0])
    b1, s1 = bp(g1c); b0, s0 = bp(g0c)
    if endB > 0: b0 = b0 + [eps - endB] if g0c[-1] > 0 else b0
    return Col(b1, s1, b0, s0)
F = lambda *x: Fval(col(*x)) / Fstar
bad1 = bad2 = 0
for tr in range(N):
    k0, k1 = sorted(rng.integers(3, 12, 2))
    g0c = np.where(np.arange(m) < k0, -1.0, 1.0); g1c = np.where(np.arange(m) < k1, -1.0, 1.0)
    pf = rng.choice([0.03, 0.1, 0.3]); g0c[rng.random(m) < pf] *= -1; g1c[rng.random(m) < pf] *= -1
    f0 = F(g0c, g1c)
    h1 = g1c.copy(); h1[inb] = 1.0; f1 = F(g0c, h1)
    h0 = g0c.copy(); h0[inb] = 1.0
    f2 = min(F(h0, h1, B) for B in np.concatenate([[0], np.geomspace(0.05, 80, 30) / (a * D)]))
    if f1 > f0 * (1 + 1e-9): bad1 += 1; print("(i) worse", round(f0, 4), round(f1, 4))
    if f2 > f1 * (1 + 1e-9): bad2 += 1; print("(ii) worse", round(f1, 4), round(f2, 4))
print(f"a={a}: N={N}  (i) worse {bad1}, (ii) worse {bad2}")
