"""Export the per-cut-pair data of the far-region certificate for a x + a y = z (a = 3, 4) as Lean
data, and re-check in exact arithmetic that the Lean-side (weighted) coefficient formulas reproduce
the far certificate's Q (on the active indices, zero elsewhere) and C.  Written with AI Assistant.
usage: python3 export_cells_a.py a out.lean"""
import sys, json, math
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'gen'))
sys.set_int_max_str_digits(10 ** 7)
from fractions import Fraction as F
import verifyD_a
import gen_geom as gg
from cont import rect_area
verifyD_a.NORM_BITS = 32
verifyD_a.GAMMA_BITS = 30
a = int(sys.argv[1]); out = sys.argv[2]
path = __import__('os').path.dirname(__import__('os').path.abspath(__file__)) + f'/../certificates/certD_{a}_{a}_1_far.json'
A = verifyD_a.main(path, return_assembly=True)
Q, C, P, m, lens, E = A["Q"], A["C"], A["P"], A["m"], A["lens"], A["E"]
far = json.load(open(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + f'/../certificates/far{a}.json'))
act = far["act"]; NA = len(act)
assert act == list(range(NA)), "active indices are not an initial segment"
Qf = [[F(x) for x in row] for row in far["Q"]]
N = 2 * m
assert all(Q[act[i], act[j]] == Qf[i][j] for i in range(NA) for j in range(NA)), "Q mismatch with far data"
assert all(Q[i, j] == 0 for i in range(N) for j in range(N) if i >= NA or j >= NA)
assert C == F(far["C"]), "C mismatch"
print("assembly == far data (Q on act, zero elsewhere; C)")
cert = json.load(open(path))
THS = [F(x) for x in cert["THS"]]
assert THS == [F(1, 100), F(3, 100), F(1, 10), F(3, 10), F(1)]
def normalize(lst):
    zf = [max(0.0, float(x)) for x in lst]; t = sum(zf)
    if t == 0:
        zf = [1.0] + [0.0] * (len(zf) - 1); t = 1.0
    zf = [x / t for x in zf]
    k = max(range(len(zf)), key=lambda i: zf[i])
    D = 2 ** 32
    o = [F(math.floor(x * D), D) for x in zf]
    o[k] = 1 - (sum(o) - o[k])
    return o
GD = 2 ** 30
rup = lambda g: F(-((-g.numerator * GD) // g.denominator), GD)
ia = F(1, a)
pos = lambda z: z if z > 0 else F(0)
TY = ["xy", "xz", "yz"]
w = [F(1), F(a - 1)]
for t, ty in enumerate(TY):
    R = E.types[ty]["W"]
    for r in range(2):
        for q in range(2):
            want = w[r] * w[q] if t == 0 else (w[r] if q == 0 else 0)
            assert int(R[r, q]) == want
def cls(t, c, d):
    if t == 0:
        if P[c + 1] + P[d + 1] <= ia: return 1
        if P[c] + P[d] >= ia: return 0
        return 2
    if a * P[c + 1] <= P[d]: return 1
    if P[d + 1] <= a * P[c]: return 0
    return 2
def clampC(t, c, d):
    if t == 0: return (ia - P[d], F(1), P[d + 1] - P[d])
    return (P[d + 1], F(a), P[d + 1] - P[d])
def arQ(t, c, d):
    al, be, H = clampC(t, c, d); x0, x1 = P[c], P[c + 1]
    return (pos(al - be * x0) ** 2 - pos(al - be * x1) ** 2 - pos(al - H - be * x0) ** 2 + pos(al - H - be * x1) ** 2) / (2 * be)
cuts = {(e["typ"], e["c"], e["d"]): e for e in cert["cuts"]}
rows = []
for t in range(3):
    hp = E.types[TY[t]]["hp"]
    for c in range(m):
        for d in range(m):
            k = cls(t, c, d)
            ar = rect_area(P[c], P[c + 1], P[d], P[d + 1], hp)
            full = lens[c] * lens[d]
            assert (k == 1) == (ar == full) and (k == 0) == (ar == 0), (t, c, d)
            if k == 2:
                assert arQ(t, c, d) == ar, ("area formula", t, c, d)
                assert P[c + 1] <= ia, ("cut cell beyond 1/a", t, c, d)
                if t == 0: assert P[d + 1] <= ia
                e = cuts[(TY[t], c, d)]
                Dd = gg.cut_data(hp, P[c], P[c + 1], P[d], P[d + 1])
                ent = dict(t=t, c=c, d=d, rho=normalize(e["rho"]), ma0=normalize(e["ma"]["0"]),
                           ma1=normalize(e["ma"]["1"]), mb0=normalize(e["mb"]["0"]),
                           mb1=normalize(e["mb"]["1"]) if t == 0 else [], kk=normalize(e["mk"]),
                           gc=rup(Dd["gc"]), gd=rup(Dd["gd"]), W=Dd["W"])
                assert (t == 0) == ("1" in e["mb"])
                rows.append(ent)
assert len(rows) == len(cuts)
def Sth(mu): return sum(mu[j + 1] * THS[j] / 2 for j in range(5))
def Sinv(mu): return sum(mu[j + 1] / (2 * THS[j]) for j in range(5))
lookup = {(r["t"], r["c"], r["d"]): r for r in rows}
def nr(t, r): return w[r] * a if t == 0 else w[r]
def nq(t, q): return w[q] * a if t == 0 else (F(a) if q == 0 else F(0))
def nR(t): return F(a * a) if t == 0 else F(a)
def inQ(t, q): return w[q] if t == 0 else (F(1) if q == 0 else F(0))
def coeffs(t, c, d):
    """(cross, const, lc0, lc1, ecS, ld0, ld1, edS)"""
    k = cls(t, c, d); full = lens[c] * lens[d]
    if k == 0: return (F(0),) * 8
    if k == 1: return (full,) + (F(0),) * 7
    r = lookup[(t, c, d)]; ar = arQ(t, c, d)
    r0, r1, r3 = r["rho"]; k0, k1 = r["kk"]
    bc = r3 * r["gc"] * lens[c]; bd = r3 * r["gd"] * lens[d]
    lc = [bc * (r["ma%d" % i][0] * nr(t, i) + Sth(r["ma%d" % i])) + r3 * r["W"] * full * k0 * nr(t, i) for i in range(2)]
    ecS = bc * (Sinv(r["ma0"]) + w[1] ** 2 * Sinv(r["ma1"]))
    ld0 = bd * (r["mb0"][0] * nq(t, 0) + Sth(r["mb0"])) + r3 * r["W"] * full * k1 * nq(t, 0)
    ld1 = (bd * (r["mb1"][0] * nq(t, 1) + Sth(r["mb1"])) + r3 * r["W"] * full * k1 * nq(t, 1)) if t == 0 else F(0)
    edS = bd * (Sinv(r["mb0"]) + (w[1] ** 2 * Sinv(r["mb1"]) if t == 0 else 0))
    const = -r0 * ar * nR(t) - r1 * (full - ar) * nR(t)
    return (r1 * full + r3 * ar, const, lc[0], lc[1], ecS, ld0, ld1, edS)
CO = {(t, c, d): coeffs(t, c, d) for t in range(3) for c in range(m) for d in range(m)}
def Qp(i, j):
    r1, e1, r2, e2 = i // m, i % m, j // m, j % m
    s = F(0)
    for t in range(3):
        s += CO[(t, e1, e2)][0] * w[r1] * inQ(t, r2)
        if e1 == e2:
            for d in range(m):
                co = CO[(t, e1, d)]
                s += (co[2 + r1] if r1 == r2 else 0) - co[7] * w[r1] * w[r2]
            for c in range(m):
                co = CO[(t, c, e1)]
                s += (co[5 + r1] if r1 == r2 else 0) - co[4] * inQ(t, r1) * inQ(t, r2)
    return s / (a * a)
ok = all(Qp(i, j) + Qp(j, i) == 2 * Q[i, j] for i in range(N) for j in range(N))
Cp = sum(co[1] - co[2] - co[3] - co[5] - co[6] for co in CO.values()) / (a * a)
print("Lean-side formulas: Q' + Q'^T == 2Q:", ok, "; C' == C:", Cp == C)
assert ok and Cp == C
# inactive rows of Q' vanish identically
assert all(Qp(i, j) == 0 and Qp(j, i) == 0 for i in range(NA, N) for j in range(N))
print("inactive rows/columns of Q' vanish")
# ---- write Lean data
def rat(x):
    x = F(x); return f"({x.numerator}/{x.denominator} : ℚ)" if x.denominator != 1 else f"({x.numerator} : ℚ)"
def lst(v): return "[" + ", ".join(rat(x) for x in v) + "]"
L = [f"/- AUTO-GENERATED by export_cells_a.py (AI Assistant): grid and per-cut-pair data of the a = {a}",
     "   far-region certificate (normalised multipliers, bathtub constants rounded up to 2^-30). -/",
     "import Axay34.CellTools\n", f"namespace Axay34.A{a}.Cl\n", "open Axay34.Cell\n",
     "set_option maxRecDepth 100000\n",
     "def Pl : List ℚ := " + lst(P) + "\n",
     f"/-- (type, c, d, data); type 0 = xy (s+t ≤ 1/{a}), 1 = xz, 2 = yz ({a}s < t) -/"]
L.append("def cutList : List (ℕ × ℕ × ℕ × CutE) := [")
items = []
for r in rows:
    items.append(f"  ({r['t']}, {r['c']}, {r['d']}, ⟨{rat(r['rho'][0])}, {rat(r['rho'][1])}, {rat(r['rho'][2])}, "
                 f"{lst(r['ma0'])}, {lst(r['ma1'])}, {lst(r['mb0'])}, {lst(r['mb1'])}, {rat(r['kk'][0])}, {rat(r['kk'][1])}, "
                 f"{rat(r['gc'])}, {rat(r['gd'])}, {rat(r['W'])}⟩)")
L.append(",\n".join(items) + "]\n")
L.append(f"end Axay34.A{a}.Cl\n")
open(out, "w").write("\n".join(L))
print("wrote", out, "with", len(rows), "cut entries; m =", m, "NA =", NA)
