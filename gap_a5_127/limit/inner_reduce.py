"""Check the inner-layer reduction against the exact F (Col / Fval).
Class: G = -1 on [0, l/a]; arbitrary (few switches) on [l/a, l]; g0=g1=+ on [l, eps-B]; g0=-, g1=+ on [eps-B, eps].
Reduced: F = int_0^l 2(1-G)A ds + (4/a^2) int_0^l s 1[g0=-] ds + 4 int_{l/a}^{eps^2-B/a} P_+ + 4 int_{eps^2-B/a}^{eps^2} P_-  + 4B^2/a,
A(s) = int_0^s (1 - G sigma).   usage: python3 inner_reduce.py a"""
import sys
exec(open('/mnt/project-files/axay-gap/limit/check_decomp.py').read().split("for t in range(4)")[0])
l = 2 * eps * eps
def reduced(b1, b0, B, n=200000):
    s = (np.arange(n) + 0.5) * (l / n); ds = l / n
    sw = lambda b, x: np.where(np.searchsorted(np.array(b), x) % 2 == 0, -1.0, 1.0)
    g1 = sw(b1, s); g0 = sw(b0, s); G = g0 / a + lam * g1
    P = np.cumsum(G) * ds - G * ds / 2; sg = np.sign(P)
    A = np.cumsum(1 - G * sg) * ds - (1 - G * sg) * ds / 2
    t1 = np.sum(2 * (1 - G) * A) * ds
    t2 = 4 / a**2 * np.sum(s * (g0 < 0)) * ds
    Te = eps * eps - B / a
    t3 = 4 * np.sum(np.where((s >= l / a) & (s < Te), np.maximum(P, 0), 0)) * ds
    t4 = 4 * np.sum(np.where((s >= Te) & (s < eps * eps), np.maximum(-P, 0), 0)) * ds
    return t1 + t2 + t3 + t4 + 4 * B * B / a
p = 4 * a / D; q = (8 * a * a + 4 * a - 2) / D; r = (4 * a + 2) / D
tests = [([r], [p], eps - q)]
for k in range(4):
    nb1 = 2 * rng.integers(0, 2) + 1; nb0 = 2 * rng.integers(0, 2) + 1
    b1 = sorted(rng.uniform(l / a * 1.01, 0.6 * eps * eps, nb1)); b0 = sorted(rng.uniform(l / a * 1.01, 0.6 * eps * eps, nb0))
    tests.append((list(b1), list(b0), rng.uniform(0, 2) / (a * D)))
for b1, b0, B in tests:
    c = Col(b1, -1.0, b0 + [eps - B], -1.0)
    print(f"F/F*={Fval(c)/Fstar:.6f}  reduced/F*={reduced(b1, b0, B)/Fstar:.6f}")
