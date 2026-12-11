"""Check F = L_eps(G) + R(g):  L_eps = eps^2/2 + int_0^eps G(s)P(eps-s)ds - 2 int_0^eps |P|,
R = 2 int_0^{eps^2} (|P(t)| + g0(at) P(t)) dt >= 0  (tail g0 optimal).  usage: python3 check_decomp.py a"""
import sys
a_ = sys.argv[1]; sys.argv = ['x', a_, '0']
exec(open('stationary_search.py').read().split("rng = np.random")[0])
from scipy.integrate import quad
rng = np.random.default_rng(5)
def parts(c):
    pts = sorted(set(list(c.Gx) + [x / a for x in c.Ix if x / a < eps]))
    J = sum(quad(lambda s: (val(c.h0, s) / a + lam * val(c.g1, s)) * c.P(eps - s), u, v)[0] for u, v in zip(pts, pts[1:]))
    T = sum(quad(lambda t: abs(c.P(t)), u, v)[0] for u, v in zip(pts, pts[1:]))
    Le = eps**2 / 2 + J - 2 * T
    pr = [p for p in pts if p <= eps * eps] + [eps * eps]
    R = 2 * sum(quad(lambda t: abs(c.P(t)) + val(c.g0, a * t) * c.P(t), u, v)[0] for u, v in zip(pr, pr[1:]) if v > u)
    return Le, R
for t in range(4):
    c = Col(np.sort(rng.random(rng.integers(1, 6)) * eps), -1.0, np.sort(rng.random(rng.integers(0, 6)) * eps), rng.choice([-1.0, 1.0]))
    Le, R = parts(c); print(f"F/F*={Fval(c)/Fstar:.6f}  (L+R)/F*={(Le+R)/Fstar:.6f}  L/F*={Le/Fstar:.4f} R/F*={R/Fstar:.4f}")
p = 4 * a / D; q = (8 * a * a + 4 * a - 2) / D; r = (4 * a + 2) / D
c = Col([r], -1.0, [p, q], -1.0); Le, R = parts(c)
print(f"g*: F/F*={Fval(c)/Fstar:.6f}  L/F*={Le/Fstar:.6f}  R/F*={R/Fstar:.6f}")
