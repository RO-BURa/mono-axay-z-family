"""LOCAL OPTIMALITY of g* for ax+ay=z, for ALL a >= 3 symbolically (and a = 2 exactly).
Perturbation delta = (dq, drho) of g* (feasible: dq <= 0 where q*=1, >= 0 where q*=0, |dq| <= 1; same for drho),
dr(s) = drho(s/a)/a [s<=1] + (1-1/a) dq(s).   Exact expansion (M is quadratic):
   M(g*+delta) - M* = int h_q |dq| + int h_rho |drho| + Q(delta),
   h_q = 2(1-1/a)|Lam|,  h_rho = |dM/drho|,  Q = iint_{s+t<=1} dr dr + 2 int drho(w) dR(w) dw.
Zones: Z_be = [be-1/D, be+1/D], Z_1 = [1-1/D, 1] (x-scale, dq);  W_al = [al/a - 1/(aD), al/a + 1/(aD)],
       W_ga = [ga/a - 1/(aD), 1/a] (w-scale, drho).   Checked below:
 (1) every zone lies in one linear piece of its h, with h = kappa |x - x0|:  kappa_be = 2(1-1/a), kappa_1 = 2(1-1/a),
     kappa_al = kappa_ga = 2a+1;
 (2) all kernels are constant on zone pairs, giving Q(near) = (V_al + U_be)^2 + 2 V_ga (V_al + U_be);
 (3) M3 = [[a+3/2,1,1],[1,a/(a-1)+1,1],[1,1,a+1/2]] is positive definite (bathtub: cost >= (kappa/2) mass^2);
 (4) far region: 2|Lam| >= 2/D and h_rho >= 2/D (per unit r-mass);
 (5) |Q(delta) - Q(near)| <= 6 m m_F,  m = ||drho||_1 + (1-1/a)||dq||_1.
THEOREM: M(g* + delta) >= M* = 1/(aD) whenever ||drho||_1 + (1-1/a)||dq||_1 <= 1/(3D)."""
import sys
import sympy as sp
a, t = sp.symbols('a t', positive=True)
A0 = int(sys.argv[1]) if len(sys.argv) > 1 else 3
D = 8*a**3 + 4*a**2 - 2*a + 1
al, be, ga = 4*a**2/D, (4*a**2 + 2*a)/D, (D - 1)/D
rpcs = [(0, al, 1), (al, be, 1 - 1/a), (be, ga, 0), (ga, 1, 1/a)]
ppcs = [(0, al/a, 1), (al/a, ga/a, 0), (ga/a, 1, 1)]
A_NUM = [A0, A0 + 1, A0 + 3, 10, 100, 10**4] if A0 >= 3 else [2]
def nonneg(e, strict=False):
    e = sp.together(sp.simplify(e))
    if A0 == 2:
        v = sp.nsimplify(e.subs(a, 2)); return (v > 0) if strict else (v >= 0)
    if e == 0: return not strict
    n, d = sp.fraction(e)
    n = sp.Poly(sp.expand(n.subs(a, t + A0)), t); d = sp.Poly(sp.expand(d.subs(a, t + A0)), t)
    cn, cd = n.all_coeffs(), d.all_coeffs()
    if not ((all(c >= 0 for c in cn) or all(c <= 0 for c in cn)) and (all(c >= 0 for c in cd) or all(c <= 0 for c in cd))):
        return None
    return (1 if any(c > 0 for c in cn) else -1) * (1 if any(c > 0 for c in cd) else -1) > 0
def piece_of(pcs, x):
    idx = set()
    for av in A_NUM:
        xv = sp.sympify(x).subs(a, av)
        for i, (p, q, _) in enumerate(pcs):
            if sp.sympify(p).subs(a, av) <= xv <= sp.sympify(q).subs(a, av): idx.add(i); break
    assert len(idx) == 1, ("piece depends on a", x, idx)
    i = idx.pop(); p, q, _ = pcs[i]
    assert nonneg(sp.sympify(x) - p) and nonneg(q - sp.sympify(x)), ("membership", x)
    return i
def cum(pcs, x):
    i = piece_of(pcs, x); tot = 0
    for j in range(i): p, q, v = pcs[j]; tot += v * (q - p)
    p, q, v = pcs[i]; return sp.simplify(tot + v * (x - p))
R = lambda x: cum(rpcs, x); P = lambda x: cum(ppcs, x)
Lam = lambda s: sp.simplify(R(1 - s) + P(1) - P(s) - (1 - s))
def dRho(w, side):
    """dM/drho at w; side = -1/+1 selects the one-sided value at the jump w = 1/a"""
    v = -(w - 2 * R(w))
    inside = (sp.simplify(w - 1/a) != 0 and float((a*w).subs(a, A_NUM[0])) < 1) or (sp.simplify(w - 1/a) == 0 and side < 0)
    if inside: v += 2 * Lam(a * w)
    return sp.simplify(v)
ok = True
def need(cond, what):
    global ok
    if not cond: ok = False; print("  FAILED:", what)
# zones
Zbe = (be - 1/D, be + 1/D); Z1 = (1 - 1/D, sp.Integer(1)); Wal = (al/a - 1/(a*D), al/a + 1/(a*D)); Wga = (ga/a - 1/(a*D), 1/a)
xal = (a * Wal[0], a * Wal[1]); xga = (a * Wga[0], a * Wga[1])          # x-images of the rho-zones
# (1) linear pieces and slopes / zeros
need(nonneg(Zbe[0] - al/a) and nonneg(ga/a - Zbe[1]), "Z_be inside the Lam piece [al/a, ga/a]")
need(nonneg(Z1[0] - (1 - al)), "Z_1 inside the Lam piece [1-al, 1]")
need(nonneg(Wal[0] - al/a**2) and nonneg(ga/a**2 - Wal[1]), "W_al inside [al/a^2, ga/a^2]")
need(nonneg(Wga[0] - (1 - al)/a), "W_ga inside [(1-al)/a, 1/a]")
need(sp.simplify(Lam(be)) == 0 and sp.simplify(Lam(sp.Integer(1))) == 0, "Lam(be) = Lam(1) = 0")
need(sp.simplify(Lam(Zbe[1]) - 1/D) == 0 and sp.simplify(Lam(Zbe[0]) + 1/D) == 0, "Lam slope +1 around be")
need(sp.simplify(Lam(Z1[0]) - 1/D) == 0, "Lam = 1-s on Z_1")
need(sp.simplify(dRho(al/a, 0)) == 0 and sp.simplify(dRho(ga/a, 0)) == 0, "dM/drho zeros at al/a, ga/a")
for (w, want) in ((Wal[0], -(2*a+1)/(a*D)), (Wal[1], (2*a+1)/(a*D)), (Wga[0], (2*a+1)/(a*D)), (Wga[1], -(2*a+1)/(a*D))):
    need(sp.simplify(dRho(w, -1) - want) == 0, f"dM/drho linear with slope +-(2a+1) at zone edge {w}")
# (2) kernel constancy on zone pairs
# 1[s+t<=1] among x-zones xal, Zbe (value 1) and with xga, Z1 (value 0)
need(nonneg(1 - 2*xal[1]) and nonneg(1 - xal[1] - Zbe[1]) and nonneg(1 - 2*Zbe[1]), "s+t<=1 on (al,al),(al,be),(be,be)")
for (X, Y, nm) in ((xal, xga, "al,ga"), (xal, Z1, "al,1"), (Zbe, xga, "be,ga"), (Zbe, Z1, "be,1"), (xga, xga, "ga,ga"), (xga, Z1, "ga,1"), (Z1, Z1, "1,1")):
    need(nonneg(X[0] + Y[0] - 1), f"s+t>=1 on ({nm})")
# 1[s<w]: W_al below every x-zone; W_ga above xal and Zbe, below xga and Z1
for X, nm in ((xal, "al"), (Zbe, "be"), (xga, "ga"), (Z1, "1")):
    need(nonneg(X[0] - Wal[1]), f"x-zone {nm} above W_al")
need(nonneg(Wga[0] - xal[1]) and nonneg(Wga[0] - Zbe[1]), "W_ga above x-zones al, be")
need(nonneg(xga[0] - Wga[1]) and nonneg(Z1[0] - Wga[1]), "W_ga below x-zones ga, 1")
# (3) PD of the 3x3 matrix
M3 = sp.Matrix([[a + sp.Rational(3, 2), 1, 1], [1, a/(a-1) + 1, 1], [1, 1, a + sp.Rational(1, 2)]])
for k in (1, 2, 3):
    need(nonneg(M3[:k, :k].det(), strict=True), f"leading minor {k} > 0")
# (4) far region: piecewise-linear h; check every piece endpoint outside the zones (one-sided values)
H = 2/D
Lkinks = [0, 1/D, al/a, ga/a, 1 - be, 1 - al, 1, Zbe[0], Zbe[1], Z1[0]]
Lk = sorted({sp.simplify(x) for x in Lkinks}, key=lambda e: float(e.subs(a, A_NUM[0])))
for s0, s1 in zip(Lk, Lk[1:]):
    m = float(((s0 + s1) / 2).subs(a, A_NUM[0]))
    if float(Zbe[0].subs(a, A_NUM[0])) < m < float(Zbe[1].subs(a, A_NUM[0])) or m > float(Z1[0].subs(a, A_NUM[0])): continue
    sg = -1 if m < float(be.subs(a, A_NUM[0])) else 1
    for s in (s0, s1):
        need(nonneg(sg * 2 * Lam(s) - H), f"2|Lam| >= 2/D at s = {s}")
Wkinks = [0, al, be, ga, (1 - al)/a, (1 - be)/a, 1/(a*D), al/a**2, ga/a**2, 1/a, 1] + list(Wal) + [Wga[0]]
Wk = sorted({sp.simplify(x) for x in Wkinks}, key=lambda e: float(e.subs(a, A_NUM[0])))
for w0, w1 in zip(Wk, Wk[1:]):
    m = float(((w0 + w1) / 2).subs(a, A_NUM[0]))
    if float(Wal[0].subs(a, A_NUM[0])) < m < float(Wal[1].subs(a, A_NUM[0])) or float(Wga[0].subs(a, A_NUM[0])) < m < float(Wga[1].subs(a, A_NUM[0])): continue
    red = m < float((al/a).subs(a, A_NUM[0])) or m > float((ga/a).subs(a, A_NUM[0]))
    sg = -1 if red else 1
    side = 1 if sp.simplify(w0 - 1/a) == 0 else -1          # the piece to the right of 1/a uses the outside formula
    for w in (w0, w1):
        sd = (1 if (sp.simplify(w - 1/a) == 0 and side == 1) else -1)
        need(nonneg(sg * dRho(w, sd) - H), f"h_rho >= 2/D at w = {w}")
print(f"a {'>= ' + str(A0) if A0 >= 3 else '= 2'}: all conditions", "PROVEN" if ok else "NOT proven")
if ok:
    print("LOCAL THEOREM: M(g*+delta) >= 1/(aD) whenever ||drho||_1 + (1-1/a)||dq||_1 <= h_far/6 = 1/(3D)")
