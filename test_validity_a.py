"""Direct test of the relaxation inequality behind a far-region certificate:
   F(g) >= T + C + x^T Q x     (x = cell averages of the group functions; Q, C assembled from the certificate)
on random colourings that vary INSIDE the cells: every residue class gets its own random +-1 step function on a
much finer random grid (so group averages are fractional and cells are cut in arbitrary places).  F(g) exact."""
import sys, random
from fractions import Fraction as F
import verifyD_a
from mono3 import Eq

path = sys.argv[1]; trials = int(sys.argv[2]) if len(sys.argv) > 2 else 20
A = verifyD_a.main(path, return_assembly=True)
E, P, m, K, N, Q, C, T = (A[k] for k in ("E", "P", "m", "K", "N", "Q", "C", "T"))
a, b, c = E.a, E.b, E.c
Eq_ = Eq(a, b, c)
groups = E.groups
rnd = random.Random(7)
worst = None
for t in range(trials):
    # fine grid: each SDP cell split at 3 random rational points
    pts = set(P)
    for i in range(m):
        for _ in range(3):
            pts.add(P[i] + (P[i + 1] - P[i]) * F(rnd.randint(1, 999), 1000))
    pts = sorted(pts)
    mode = t % 3
    vals = []
    for r in range(Eq_.L):
        row = []
        for j in range(len(pts) - 1):
            mid = (pts[j] + pts[j + 1]) / 2
            if mode == 0:
                v = rnd.choice([-1, 1])
            else:   # near the conjectured optimum, with random flips
                D = 8 * a**3 + 4 * a**2 - 2 * a + 1
                p1, p2, q = F(4 * a, D), F(8 * a * a + 4 * a - 2, D), F(4 * a + 2, D)
                gs = (-1 if mid < p1 else (1 if mid < p2 else -1)) if r == 0 else (-1 if mid < q else 1)
                v = gs if rnd.random() < (0.97 if mode == 1 else 0.8) else -gs
            row.append(F(v))
        vals.append(row)
    Fv = Eq_.F_step(pts, vals)
    # cell averages per group
    x = []
    for gi, grp in enumerate(groups):
        for i in range(m):
            tot = F(0)
            for j in range(len(pts) - 1):
                if P[i] <= pts[j] and pts[j + 1] <= P[i + 1]:
                    tot += sum(vals[r][j] for r in grp) * (pts[j + 1] - pts[j])
            x.append(tot / (len(grp) * (P[i + 1] - P[i])))
    qf = sum(Q[i, j] * x[i] * x[j] for i in range(N) for j in range(N) if Q[i, j] != 0)
    slack = Fv - (T + C + qf)
    worst = slack if worst is None or slack < worst else worst
    print(f"trial {t} (mode {mode}): F(g) = {float(Fv):+.6e}   relaxation lower bound = {float(T + C + qf):+.6e}   slack {float(slack):+.3e}", flush=True)
    assert slack >= 0, "relaxation inequality VIOLATED"
print(f"all {trials} trials satisfy F(g) >= T + C + x^T Q x  (min slack {float(worst):.3e})")
