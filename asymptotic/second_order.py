"""Second-order term of 8a^2 * Jmin(a)  (ax + ay = z, continuum model).

Exact rational evaluation of the continuum count for the 3-breakpoint family that contains g*:
  s-units: s = x / (n/a) in [0,1];  w = z / n in [0,1];  r(s) = rho(s/a)/a + (1-1/a) q(s).
  non-multiples q : red on [0, be), blue after
  multiples       : red on x-positions [0, al) and [ga, 1], blue on [al, ga)   (rho(w) on w <= 1/a)
  z-only multiples (w > 1/a): red
  M = 1/2 - Nxy - Nxz  (normalised by (n/a)^2),   J = a^2 M  (xi-units, as in Lean),  f := 8 a^2 J = 8 a^4 M.
Known: half colouring f = 1; g* (al, be, ga) = (4a^2, 4a^2+2a, D-1)/D gives f = 8a^3/D, D = 8a^3+4a^2-2a+1.
This script isolates which breakpoint carries the -1/(2a) term and compares with Lemma C's ideal bound.
"""
from fractions import Fraction as F
import sympy as sp


def tri_area(x0, x1, y0, y1, c=F(1)):
    """area of {(s,t) in [x0,x1]x[y0,y1] : s + t <= c}"""
    pts = sorted(set([x0, x1] + [v for v in (c - y1, c - y0) if x0 < v < x1]))
    f = lambda s: max(F(0), min(y1, c - s) - y0)
    return sum((q - p) * (f(p) + f(q)) / 2 for p, q in zip(pts, pts[1:]))


def lt_area(x0, x1, y0, y1):
    """area of {(s,w) in [x0,x1]x[y0,y1] : s < w}"""
    pts = sorted(set([x0, x1] + [v for v in (y0, y1) if x0 < v < x1]))
    f = lambda s: max(F(0), y1 - max(y0, s))
    return sum((q - p) * (f(p) + f(q)) / 2 for p, q in zip(pts, pts[1:]))


def b(p, q):
    return p + q - 2 * p * q


def pieces(bps, vals):
    return [(bps[i], bps[i + 1], vals[i]) for i in range(len(vals)) if bps[i] < bps[i + 1]]


def value_at(pcs, x):
    for (x0, x1, v) in pcs:
        if x0 <= x < x1:
            return v
    return pcs[-1][2]


def M_family(a, al, be, ga):
    a = F(a)
    rho = pieces([F(0), al / a, ga / a, F(1)], [F(1), F(0), F(1)])
    q = pieces([F(0), be, F(1)], [F(1), F(0)])
    bps = sorted(set([F(0), F(1), al, be, ga]))
    r = []
    for p0, p1 in zip(bps, bps[1:]):
        m = (p0 + p1) / 2
        r.append((p0, p1, value_at(rho, m / a) / a + (1 - 1 / a) * value_at(q, m)))
    Nxy = F(1, 2) * sum(b(u, v) * tri_area(p0, p1, q0, q1) for (p0, p1, u) in r for (q0, q1, v) in r)
    Nxz = sum(b(u, v) * lt_area(p0, p1, q0, q1) for (p0, p1, u) in r for (q0, q1, v) in rho)
    return F(1, 2) - Nxy - Nxz


def f_family(a, al, be, ga):
    return 8 * F(a) ** 4 * M_family(a, al, be, ga)


def opt1(g, x0, h):
    """exact minimiser of a function that is quadratic near x0: parabola through x0-h, x0, x0+h,
    checked at a fourth point"""
    y0, y1, y2 = g(x0 - h), g(x0), g(x0 + h)
    A = (y0 - 2 * y1 + y2) / (2 * h * h)
    B = (y2 - y0) / (2 * h)
    xs = x0 - B / (2 * A)
    pred = lambda x: y1 + B * (x - x0) + A * (x - x0) ** 2
    t = x0 + h / 3
    assert g(t) == pred(t), "not quadratic on this window"
    assert g(xs) == pred(xs), "minimiser outside the quadratic window"
    return xs, g(xs), A


def main():
    A = sp.symbols('a', positive=True)
    D = 8 * A**3 + 4 * A**2 - 2 * A + 1
    print("== series in 1/a ==")
    for name, e in [("g*            8a^3/D", 8 * A**3 / D),
                    ("Lemma C ideal 2a/(2a+1)", 2 * A / (2 * A + 1)),
                    ("best threshold 8a^4/(8a^4+2a^2)", 8 * A**4 / (8 * A**4 + 2 * A**2))]:
        print(f"  {name:34s} = {sp.series(e, A, sp.oo, 4)}")
    print()
    print("== exact values in the g*-family (f = 8a^2 J) ==")
    print(" a     | half | multiples' first boundary only     | non-mult. boundary only | last boundary only | g* = 8a^3/D")
    print("       |  f   |  f            a(1-f)   xi-shift*a   |  a(1-f)                 |  a(1-f)            |  f            a(1-f)")
    for a in [4, 8, 16, 32, 64, 128, 256, 1024]:
        aF = F(a)
        half = (1 / (2 * aF), 1 / (2 * aF), F(1))
        fh = f_family(a, *half)
        # 1) multiples' first boundary al
        x0 = 1 / (2 * aF) - 1 / (4 * aF**2)
        al_s, f_al, _ = opt1(lambda x: f_family(a, x, half[1], half[2]), x0, F(1, 1000 * a**3))
        shift = (1 / (2 * aF) - al_s) * aF          # shift in xi-units
        # 2) non-multiples boundary be (beyond al = 1/(2a)); it can only move right of al
        be_s, f_be, _ = opt1(lambda x: f_family(a, half[0], x, half[2]), 1 / (2 * aF) + 1 / (8 * aF**4), F(1, 100 * a**5))
        # 3) last boundary ga
        ga_s, f_ga, _ = opt1(lambda x: f_family(a, half[0], half[1], x), 1 - 1 / (8 * aF**3), F(1, 100 * a**4))
        assert f_al == 1 - F(1, 2 * a + 3) and shift == F(1, 4 * a + 6)
        assert be_s == 1 / (2 * aF) and f_be == 1 and ga_s == 1 and f_ga == 1
        # the non-multiples' boundary moved left of the multiples' one also costs (f > 1)
        assert all(f_family(a, half[0], 1 / (2 * aF) - F(k, 10 * a**3), half[2]) > 1 for k in (1, 2, 3))
        Dv = 8 * a**3 + 4 * a**2 - 2 * a + 1
        fg = f_family(a, F(4 * a * a, Dv), F(4 * a * a + 2 * a, Dv), F(Dv - 1, Dv))
        assert fg == F(8 * a**3, Dv)
        print(f" {a:5d} | {float(fh):.0f}    | {float(f_al):.10f} {float(a*(1-f_al)):.6f} {float(shift*a):.6f}  |"
              f" {float(a*(1-f_be)):.3e}               | {float(a*(1-f_ga)):.3e}         |"
              f" {float(fg):.10f} {float(a*(1-fg)):.6f}")
    print("   (xi-shift*a: optimal shift of the multiples' first boundary, in xi-units, times a; heuristic 1/4)")
    print("   checked exactly: multiples' boundary alone gives f = 1 - 1/(2a+3) at shift 1/(4a+6);")
    print("   the non-multiples' boundary alone and the last boundary alone cannot improve on f = 1 (optimum stays at the half colouring)")
    print()
    print("== heuristic for the multiples' shift: Delta f = 8a^2 (-delta/(2a^2) + delta^2/a), delta in xi-units ==")
    for a in [64, 1024]:
        aF = F(a)
        for k in [F(1, 8), F(1, 4), F(1, 2)]:
            delta = k / aF
            ex = f_family(a, 1 / (2 * aF) - delta / aF, 1 / (2 * aF), F(1)) - 1
            heur = 8 * aF**2 * (-delta / (2 * aF**2) + delta**2 / aF)
            exact_formula = -4 * delta + (8 * aF + 12) * delta**2
            assert ex == exact_formula
            print(f"  a={a:5d} delta={str(k)+'/a':6s}  exact Delta f = {float(ex): .8e}   heuristic 8a^2(-d/(2a^2)+d^2/a) = {float(heur): .8e}")
    print("   exact in every case: Delta f = -4 delta + (8a+12) delta^2  =>  delta* = 1/(4a+6),  f = 1 - 1/(2a+3)")
    print()
    print("== Lemma C (B = 1/2, e0 -> 0) versus g* ==")
    for a in [4, 16, 64, 256, 1024]:
        lc = F(2 * a, 2 * a + 1)
        Dv = 8 * a**3 + 4 * a**2 - 2 * a + 1
        g = F(8 * a**3, Dv)
        print(f"  a={a:5d}  Lemma C ideal 2a/(2a+1) = {float(lc):.10f}   g* = {float(g):.10f}"
              f"   a^2 (g* - LemmaC) = {float(a*a*(g-lc)):.6f}")
    print("   (difference -> 1/4 * 1/a^2: the two agree to second order)")
    print()
    print("== where the proof's 800/a goes (tau = 800/a, eps = 2/a, delta = tau/8 = 100/a) ==")
    a = sp.symbols('a', positive=True)
    tau = 800 / a
    eps, delta = 2 / a, tau / 8
    factors = {"(1-2 delta)^2   threshold position (Case I vs Case II)": (1 - 2 * delta)**2,
               "(1-12 eps)^2    ladder K (threshold c >= (1-12eps) b)": (1 - 12 * eps)**2,
               "(1-25eps-5/a)^2 e0 = 5 eps c + c/a in Lemma C": (1 - 25 * eps - 5 / a)**2,
               "2a/(2a+1)       Lemma C itself (the true second-order term)": 2 * a / (2 * a + 1)}
    tot = 0
    for k, v in factors.items():
        c1 = sp.limit(a * (1 - v), a, sp.oo)
        tot += c1
        print(f"  {k:62s}: loses {c1}/a")
    print(f"  total first-order loss of the Case I bound: {tot}/a  (the theorem states 800/a; the rest is slack)")


if __name__ == "__main__":
    main()
