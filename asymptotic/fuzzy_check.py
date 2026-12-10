"""Fuzzy boundaries of the non-multiples near g*  (SECOND_ORDER.md, section 4).

g* in xi-units: non-multiples red on [0,B), multiples red on [0,A1) and [A2,a], z-only multiples red.
Replace q near B by a fuzzy window of half-width w (q = 1/2 there, or alternating red/blue cells of
width w/4), keep the mass, then re-optimise the multiples' first boundary A1 (exactly, 1-d parabola).
Prints 8a^2 J - 8a^3/D: a positive value means the fuzzy colouring is worse than g*.
"""
from fractions import Fraction as F
from second_order import tri_area, lt_area, b, opt1
from threshold_class_check import steps_eval


def J_general(a, q, mu, rhoL):
    a = F(a)
    bps = sorted(set([F(0), F(1)] + [x0 / a for (x0, _, _) in q if x0 / a < 1] + [x0 / a for (x0, _, _) in mu if x0 / a < 1]))
    r = []
    for p0, p1 in zip(bps, bps[1:]):
        m = (p0 + p1) / 2
        r.append((p0, p1, steps_eval(mu, a * m) / a + (1 - 1 / a) * steps_eval(q, a * m)))
    wb = sorted(set([F(0), 1 / a, F(1)] + [x0 / a**2 for (x0, _, _) in mu] + [x0 / a for (x0, _, _) in rhoL if x0 > 1]))
    rho = []
    for p0, p1 in zip(wb, wb[1:]):
        m = (p0 + p1) / 2
        rho.append((p0, p1, steps_eval(mu, a * a * m) if m < 1 / a else steps_eval(rhoL, a * m)))
    Nxy = F(1, 2) * sum(b(u, v) * tri_area(p0, p1, q0, q1) for (p0, p1, u) in r for (q0, q1, v) in r)
    Nxz = sum(b(u, v) * lt_area(p0, p1, q0, q1) for (p0, p1, u) in r for (q0, q1, v) in rho)
    return a * a * (F(1, 2) - Nxy - Nxz)


def main():
    for a in [16, 64, 256]:
        aF = F(a)
        D = 8 * a**3 + 4 * a**2 - 2 * a + 1
        B, A1, A2 = F(4 * a**3 + 2 * a**2, D), F(4 * a**3, D), F(a * (D - 1), D)
        rhoL = [(F(1), aF, F(1))]
        base = F(8 * a**3, D)
        print(f"a = {a}:  8a^3/D = {float(base):.10f}")
        for k in [3, 2, 1]:
            w = F(1, 4 * a**k)
            for kind in ["half", "alternating"]:
                if kind == "half":
                    q = [(F(0), B - w, F(1)), (B - w, B + w, F(1, 2)), (B + w, aF, F(0))]
                else:
                    cells = [B - w + i * w / 4 for i in range(9)]
                    q = [(F(0), cells[0], F(1))] + [(cells[i], cells[i + 1], F((i + 1) % 2)) for i in range(8)] + [(cells[8], aF, F(0))]
                g = lambda x: 8 * aF**2 * J_general(a, q, [(F(0), x, F(1)), (x, A2, F(0)), (A2, aF, F(1))], rhoL)
                try:
                    xs, val, _ = opt1(g, A1, w / 64 if w / 64 < (B - w - A1) / 4 else (B - w - A1) / 4)
                    tag = "A1 re-optimised"
                except AssertionError:
                    val, tag = g(A1), "A1 of g*"
                print(f"   window half-width 1/(4a^{k}) {kind:11s}: 8a^2 J - 8a^3/D = {float(val - base): .3e}   ({tag})")


if __name__ == "__main__":
    main()
