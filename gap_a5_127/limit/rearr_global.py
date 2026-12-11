"""Global test: random (g0 head, g1) on [0,eps] with multiscale cells; compare exact F(g) with
min_B F(sort G on [0,eps] nondecreasing, then g0 := - on [eps-B, eps]). usage: a seed N"""
import sys
a_ = sys.argv[1]; seed = int(sys.argv[2]); N = int(sys.argv[3]); sys.argv = ['x', a_, '0']
exec(open('/mnt/project-files/axay-gap/landscape/stationary_search.py').read().split("rng = np.random")[0])
rng = np.random.default_rng(seed)
edges = np.unique(np.concatenate([np.linspace(0, 2 * eps**2, 17), np.linspace(2 * eps**2, eps, 9)]))
def col(g0c, g1c, E, endB=0.0):
    def bps(c):
        return [E[k] for k in range(1, len(c)) if c[k] != c[k - 1]], c[0]
    b1, s1 = bps(g1c); b0, s0 = bps(g0c)
    if endB > 0:
        if g0c[-1] > 0: b0 = b0 + [eps - endB]
        else: b0 = [x for x in b0 if x < eps - endB]   # already - at end
    return Col(b1, s1, b0, s0)
def Fg(g0c, g1c): return Fval(col(g0c, g1c, edges)) / Fstar
def Fsorted(g0c, g1c):
    G = g0c / a + lam * g1c; o = np.argsort(G, kind="stable"); w = np.diff(edges)[o]
    E = np.concatenate([[0], np.cumsum(w)]); s0, s1 = g0c[o], g1c[o]
    return min(Fval(col(s0, s1, E, B)) for B in np.concatenate([[0], np.geomspace(0.05, 50, 25) / (a * D)])) / Fstar
worse = 0
for tr in range(N):
    m = len(edges) - 1
    k0, k1 = sorted(rng.integers(2, 12, 2))
    g0c = np.where(np.arange(m) < k0, -1.0, 1.0); g1c = np.where(np.arange(m) < k1, -1.0, 1.0)
    pf = rng.choice([0.05, 0.15, 0.4]); g0c[rng.random(m) < pf] *= -1; g1c[rng.random(m) < pf] *= -1
    if rng.random() < 0.5: g0c *= 1; 
    f0 = Fg(g0c, g1c); f1 = Fsorted(g0c, g1c)
    if f1 > f0 * (1 + 1e-9): worse += 1; print("worse", round(f0, 4), round(f1, 4))
print(f"a={a}: {N} trials, sorted+endblock worse in {worse}; sample", round(f0, 3), round(f1, 3))
