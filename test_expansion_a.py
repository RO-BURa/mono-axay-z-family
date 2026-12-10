"""Exact test (rational arithmetic) of the expansion  F(g) - F* = int h0|u0| + int h1|u1| + Q(u)
for a x + a y = z on random colourings: class 0 and each class r = 1..a-1 get their own random +-1 step
function on a random rational grid; F(g) from the general reduction mono3.Eq(a, a, 1).F_step."""
import random, sys
from fractions import Fraction as F
from mono3 import Eq
from cont import rect_area
from hfun_a import H

def test(a, trials=4, m=9, seed=1):
    rnd = random.Random(seed + a)
    Hh = H(a); E = Eq(a, a, 1); ia = F(1, a)
    Fstar = F(4, a**3 * Hh.D)
    K0, K1 = Hh.kinks()
    for t in range(trials):
        pts = sorted(set([F(0), F(1), ia] + Hh.B0 + Hh.B1 + [F(rnd.randint(1, 10 * Hh.D - 1), 10 * Hh.D) for _ in range(m)]))
        cells = list(zip(pts, pts[1:]))
        vals = []
        for r in range(a):
            row = []
            for (p, q) in cells:
                mid = (p + q) / 2
                gs = Hh.g0(mid) if r == 0 else Hh.g1(mid)
                row.append(F(gs if rnd.random() < 0.6 else -gs))
            vals.append(row)
        lhs = E.F_step(pts, vals) - Fstar
        # u0, u1 (u1 from the class average) per cell
        u0 = [(Hh.g0((p + q) / 2) - vals[0][i]) / 2 for i, (p, q) in enumerate(cells)]
        g1 = [sum(vals[r][i] for r in range(1, a)) / (a - 1) for i in range(len(cells))]
        u1 = [(Hh.g1((p + q) / 2) - g1[i]) / 2 for i, (p, q) in enumerate(cells)]
        def lin_int(h, lo, hi, kinks, w):
            ps = sorted({lo, hi} | {k for k in kinks if lo < k < hi})
            return sum((y - x) * h((x + y) / 2) for x, y in zip(ps, ps[1:])) * w
        L = F(0)
        for i, (p, q) in enumerate(cells):
            L += lin_int(Hh.h0, p, q, K0, abs(u0[i]))
            if q <= ia:
                L += lin_int(Hh.h1, p, q, K1, abs(u1[i]))
        U = [(u0[i] + (a - 1) * u1[i]) / a if q <= ia else F(0) for i, (p, q) in enumerate(cells)]
        A = sum(U[i] * U[j] * rect_area(cells[i][0], cells[i][1], cells[j][0], cells[j][1], [(1, 1, ia)])
                for i in range(len(cells)) for j in range(len(cells)) if U[i] and U[j])
        B = sum(U[i] * u0[k] * rect_area(cells[i][0], cells[i][1], cells[k][0], cells[k][1], [(a, -1, 0)])
                for i in range(len(cells)) for k in range(len(cells)) if U[i] and u0[k]) / a
        Q = 4 * (A + 2 * B)
        rhs = L + Q
        print(f"a={a} trial {t}: F-F* = {float(lhs):+.6e}   int h|u| + Q = {float(rhs):+.6e}   exact equal: {lhs == rhs}", flush=True)
        assert lhs == rhs

for a in map(int, sys.argv[1:] or ["2", "3", "4"]):
    test(a)
