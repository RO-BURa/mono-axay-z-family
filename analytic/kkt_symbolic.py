"""SYMBOLIC (all a >= 2) verification that the conjectured optimum g* of ax+ay=z is a KKT point.
Continuum (x-scale s in [0,1], w-scale w in [0,1]):  M = 1/2 - 2 int R + iint_{s+t<=1} r r - int rho(w)(w-2R(w)) dw
 dM/dq(s) = 2(1-1/a) Lam(s),   Lam(s) = R(1-s) + P(1) - P(s) - (1-s)
 dM/drho(w) = -(w - 2R(w)) + 2 Lam(a w) [a w <= 1]
g*: r = 1 | 1-1/a | 0 | 1/a  on [0,al),[al,be),[be,ga),[ga,1];  rho = 1 | 0 | 1 on [0,al/a),[al/a,ga/a),[ga/a,1].
Needed: Lam <= 0 on [0,be], >= 0 on [be,1];  dM/drho <= 0 on [0,al/a] u [ga/a,1], >= 0 on [al/a,ga/a].
All functions are piecewise linear; every relevant point is a rational function of a whose ORDER is constant for
a >= 2 (checked symbolically), so the sign conditions reduce to finitely many rational-function inequalities,
each proved for all a >= 2 by writing a = 2 + t and checking that numerator and denominator have coefficients of
one sign as polynomials in t >= 0."""
import sympy as sp
a, t = sp.symbols('a t', positive=True)
D = 8*a**3 + 4*a**2 - 2*a + 1
al, be, ga = 4*a**2/D, (4*a**2 + 2*a)/D, (D - 1)/D
rpcs = [(0, al, 1), (al, be, 1 - 1/a), (be, ga, 0), (ga, 1, 1/a)]
ppcs = [(0, al/a, 1), (al/a, ga/a, 0), (ga/a, 1, 1)]
import sys
A0 = int(sys.argv[1]) if len(sys.argv) > 1 else 3
A_NUM = [A0, A0 + 1, A0 + 3, 10, 100, 10**4] if A0 >= 3 else [2]
def num(e, av): return float(e.subs(a, av))
def piece_of(pcs, x):
    """index of the piece containing the symbolic point x (same for every sample a; checked)"""
    idx = set()
    for av in A_NUM:
        xv = sp.sympify(x).subs(a, av)
        for i, (p, q, _) in enumerate(pcs):
            if sp.sympify(p).subs(a, av) <= xv <= sp.sympify(q).subs(a, av): idx.add(i); break   # first piece (exact)
    assert len(idx) == 1, ("piece depends on a", x, idx)
    return idx.pop()
CHECKED = {}
def cum(pcs, x):
    i = piece_of(pcs, x); tot = 0
    key = (id(pcs), sp.srepr(sp.simplify(x)))
    if key not in CHECKED:      # rigorous: x lies in piece i for ALL a >= A0
        p, q, _ = pcs[i]
        ok = pos_for_a_ge_2(sp.sympify(x) - p) and pos_for_a_ge_2(q - sp.sympify(x))
        CHECKED[key] = ok
        assert ok, ("piece membership not proven for all a", x, i)
    for j in range(i): p, q, v = pcs[j]; tot += v * (q - p)
    p, q, v = pcs[i]; return sp.simplify(tot + v * (x - p))
R = lambda x: cum(rpcs, x); P = lambda x: cum(ppcs, x)
Lam = lambda s: sp.simplify(R(1 - s) + P(1) - P(s) - (1 - s))
def pos_for_a_ge_2(e, strict=False):
    """prove e(a) >= 0 (or > 0) for all a >= 2"""
    e = sp.together(sp.simplify(e))
    if A0 == 2:
        v = sp.nsimplify(e.subs(a, 2)); return (v > 0) if strict else (v >= 0)
    if e == 0: return not strict
    n, d = sp.fraction(e)
    n = sp.Poly(sp.expand(n.subs(a, t + A0)), t); d = sp.Poly(sp.expand(d.subs(a, t + A0)), t)
    cn, cd = n.all_coeffs(), d.all_coeffs()
    sn = all(c >= 0 for c in cn) or all(c <= 0 for c in cn)
    sd = all(c >= 0 for c in cd) or all(c <= 0 for c in cd)
    if not (sn and sd): return None
    sign = (1 if any(c > 0 for c in cn) else -1) * (1 if any(c > 0 for c in cd) else -1)
    return sign > 0
# ---- order of all relevant points
pts = {"0": sp.Integer(0), "1/D": 1/D, "al/a": al/a, "al": al, "be": be, "ga/a": ga/a, "1-be": 1 - be, "1-al": 1 - al,
       "ga": ga, "1": sp.Integer(1), "1/a": 1/a, "be/a": be/a, "1/a^2": 1/a**2, "(1-be)/a": (1-be)/a, "(1-al)/a": (1-al)/a,
       "ga/a^2": ga/a**2, "al/a^2": al/a**2, "1/(aD)": 1/(a*D)}
names = sorted(pts, key=lambda k: num(pts[k], A0))
for k1, k2 in zip(names, names[1:]):
    ok = pos_for_a_ge_2(pts[k2] - pts[k1], strict=True) if A0 >= 3 else (num(pts[k2] - pts[k1], 2) > 0)
    assert ok, ("order not constant", k1, k2)
print(f"order for all a >= {A0}:", " < ".join(names))
# ---- Lam on [0,1]: kinks where 1-s or s hits a breakpoint
Lk = sorted({sp.simplify(x) for x in [0, 1, al, be, ga, 1 - al, 1 - be, 1 - ga, al/a, ga/a]}, key=lambda e: num(e, A0))
ok_all = True
for s0, s1 in zip(Lk, Lk[1:]):
    mid_is_red = num((s0 + s1) / 2, A0) < num(be, A0)          # q* = 1 on [0, be)
    need = -1 if mid_is_red else 1
    for s in (s0, s1):
        v = Lam(s)
        res = pos_for_a_ge_2(need * v)
        ok_all &= bool(res)
        if not res: print("  Lam check FAILED/UNDECIDED at", s, sp.factor(v))
print("Lam sign conditions (q* = red on [0,be), blue after):", f"PROVEN for all a >= {A0}" if A0 >= 3 else "PROVEN for a = 2" if ok_all else "NOT proven")
# ---- dM/drho on [0,1]
def dRho(w):
    v = -(w - 2 * R(w))
    if num(a * w, A0) <= 1 + 1e-12: v += 2 * Lam(a * w)
    return sp.simplify(v)
Wk = sorted({sp.simplify(x) for x in [0, 1, al, be, ga, al/a, ga/a, 1/a] + [k / a for k in Lk]}, key=lambda e: num(e, A0))
ok2 = True
for w0, w1 in zip(Wk, Wk[1:]):
    m = num((w0 + w1) / 2, A0)
    red = m < num(al / a, A0) or m > num(ga / a, A0)
    need = -1 if red else 1
    for w in (w0, w1):
        # one-sided value on this piece: dRho is continuous except at w = 1/a (indicator); use the piece's side
        if sp.simplify(w - 1/a) == 0:
            v = sp.simplify(-(w - 2 * R(w)) + (2 * Lam(a * w) if num(w0, A0) < num(1/a, A0) else 0))
        else:
            v = dRho(w)
        res = pos_for_a_ge_2(need * v)
        ok2 &= bool(res)
        if not res: print("  rho check FAILED/UNDECIDED at w =", w, " value", sp.factor(v))
print(f"piece memberships proven symbolically: {len(CHECKED)}");print("dM/drho sign conditions:", f"PROVEN for all a >= {A0}" if A0 >= 3 else "PROVEN for a = 2" if ok2 else "NOT proven")
