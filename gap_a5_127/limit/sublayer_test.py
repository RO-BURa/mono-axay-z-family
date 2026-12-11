"""g* with random fine scrambles of (g0,g1) inside [0, theta], theta = c*p/a.  Exact F; compare sorted. usage: a seed N c"""
import sys
a_ = sys.argv[1]; seed = int(sys.argv[2]); N = int(sys.argv[3]); cf = float(sys.argv[4]); sys.argv = ['x', a_, '0']
exec(open('/mnt/project-files/axay-gap/landscape/stationary_search.py').read().split("rng = np.random")[0])
rng = np.random.default_rng(seed)
p = 4*a/D; q = (8*a*a+4*a-2)/D; r = (4*a+2)/D; th = cf*p/a; K = 16; w = th/K
def col(g0c, g1c):
    # cells on [0,th] then g*: g0 - on [th,p], + on [p,q], - after; g1 - on [th,r], + after
    def bps(c, tail):
        b = [k*w for k in range(1, K) if c[k] != c[k-1]]
        if c[-1] > 0: b.append(th)      # back to - at th
        return b + tail, c[0]
    b0, s0 = bps(g0c, [p, q]); b1, s1 = bps(g1c, [r])
    return Col(b1, s1, b0, s0)
worse = 0; mn = 1e9
for tr in range(N):
    g0c = -np.ones(K); g1c = -np.ones(K)
    pf = rng.choice([0.1, 0.3, 0.6]); g0c[rng.random(K) < pf] = 1; g1c[rng.random(K) < pf] = 1
    G = g0c/a + lam*g1c; o = np.argsort(G, kind="stable")
    f0 = Fval(col(g0c, g1c))/Fstar; f1 = Fval(col(g0c[o], g1c[o]))/Fstar; mn = min(mn, f0)
    if f1 > f0 + 1e-12: worse += 1; print("sorted worse", f0, f1)
print(f"a={a} theta={cf}p/a: N={N}, sorted worse {worse}, min F/F* among scrambles {mn:.8f}")
