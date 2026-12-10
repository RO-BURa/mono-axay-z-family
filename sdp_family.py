"""(compact version: only relevant variables enter the PSD matrix)
FAR-REGION SDP: as sdpG3 plus the distance constraint <w w^T, X> <= (|Omega| - 2 RAD)^2,
w_i = len_i * gstar_i on relevant cells (so the colouring is at L1-distance >= RAD from +-g*).
usage: python3 sdpG2.py a b c GRIDSPEC [maxrounds] [batch]      GRIDSPEC: u:m | bp:m:b1,b2:w:sb"""
import sys, time, json
import numpy as np, scipy.sparse as sp, cvxpy as cp
from fractions import Fraction as F
from mono3 import EqC
import gen_geom as gg

a, b, c = map(int, sys.argv[1:4]); spec = sys.argv[4]
RAD = F(sys.argv[5]); PAT = sys.argv[6]
maxrounds = int(sys.argv[7]) if len(sys.argv) > 7 else 4
batch = int(sys.argv[8]) if len(sys.argv) > 8 else 15000
seedcert = sys.argv[9] if len(sys.argv) > 9 else None
THS = [F(1, 100), F(3, 100), F(1, 10), F(3, 10), F(1)]
import os
SOLVER = os.environ.get("SDP_SOLVER", "CLARABEL")
PRUNE = os.environ.get("SDP_PRUNE", "1") == "1"
OBJ_SCALE = float(os.environ.get("SDP_OBJ_SCALE", "1"))
TIGHT = os.environ.get("SDP_TIGHT", "0") == "1"
E = EqC(a, b, c); L = E.L; K = E.K
P = gg.make_grid(spec); m = len(P) - 1
lens = [P[i + 1] - P[i] for i in range(m)]
N = K * m
I = lambda r, cell: r * m + cell
t0 = time.time()
Q0 = np.zeros((N, N))
cuts = []
for typ, D in E.types.items():
    R = D["W"]; hp = D["hp"]
    if R.sum() == 0:
        continue
    for ci in range(m):
        for di in range(m):
            full = lens[ci] * lens[di]
            ar = E.area(typ, P[ci], P[ci + 1], P[di], P[di + 1])
            if ar == 0:
                continue
            if ar == full:
                f = float(ar) / L**2
                for r in range(K):
                    for q in range(K):
                        if R[r, q]:
                            Q0[I(r, ci), I(q, di)] += f * R[r, q] / 2
                            Q0[I(q, di), I(r, ci)] += f * R[r, q] / 2
                continue
            Dd = gg.cut_data(hp, P[ci], P[ci + 1], P[di], P[di + 1])
            Dd.update(typ=typ, c=ci, d=di)
            cuts.append(Dd)
rel = np.zeros(N, dtype=bool)
rel |= np.abs(Q0).sum(axis=1) > 0
for C_ in cuts:
    Rr = E.types[C_["typ"]]["W"]
    for r_ in range(K):
        for q_ in range(K):
            if Rr[r_, q_]:
                rel[I(r_, C_["c"])] = True; rel[I(q_, C_["d"])] = True
pats = []
for part in PAT.split("|"):
    sg, bp = part.split(";")
    pats.append(([int(x) for x in sg.split(",")], [F(x) for x in bp.split(",")] if bp else []))
wex = [F(0)] * N
for r_, (sg, bp) in enumerate(pats):
    for i in range(m):
        assert all(not (P[i] < x < P[i + 1]) for x in bp)
        j = sum(1 for x in bp if x < (P[i] + P[i + 1]) / 2)
        if rel[I(r_, i)]: wex[I(r_, i)] = lens[i] * sg[j]
OMEGA = sum(abs(x) for x in wex)
BOUND = (OMEGA - 2 * RAD) ** 2
wv = np.array([float(x) for x in wex])
print(f"relevant vars {rel.sum()}/{N}, |Omega| = {OMEGA}, RAD = {RAD}, bound (|Omega|-2RAD)^2 = {float(BOUND):.6f}")
print(f"{a}x+{b}y={c}z  {spec}: L={L}, m={m}, N={N}, cut terms={len(cuts)} ({time.time()-t0:.0f}s)", flush=True)
IDX = np.nonzero(rel)[0]; n = len(IDX); CM = -np.ones(N, dtype=int); CM[IDX] = np.arange(n)
print(f"compact SDP on the {n} relevant variables", flush=True)
Xc = cp.Variable((n, n), PSD=True)
class _XV:
    def __getitem__(self, ij):
        i, j = ij
        assert CM[i] >= 0 and CM[j] >= 0, (i, j)
        return Xc[CM[i], CM[j]]
X = _XV()
xv = cp.vec(Xc, order="F")
dX = cp.diag(Xc)
qv = lambda r, cell: 1 - dX[CM[I(r, cell)]]
v = cp.Variable(len(cuts))
cons = [dX <= 1]
wvc = wv[IDX]
dist_con = (wvc @ Xc @ wvc <= float(BOUND))
rec = []          # constraint handles per cut for dual extraction
for k_, C in enumerate(cuts):
    typ, ci, di = C["typ"], C["c"], C["d"]
    R = E.types[typ]["W"]
    lc, ld = float(lens[ci]), float(lens[di])
    full, ar, kb, W, gc, gd = (float(C[x]) for x in ("full", "ar", "kb", "W", "gc", "gd"))
    pairs = [(r, q) for r in range(K) for q in range(K) if R[r, q]]
    wt = {(r, q): int(R[r, q]) for (r, q) in pairs}
    nR = sum(wt.values())
    Z = sum(wt[(r, q)] * X[I(r, ci), I(q, di)] for (r, q) in pairs)
    h0 = v[k_] >= -ar * nR
    h1 = v[k_] >= full * Z - (full - ar) * nR
    rows_r = sorted(set(r for r, q in pairs)); cols_q = sorted(set(q for r, q in pairs))
    Aa = cp.Variable(len(rows_r)); Ab = cp.Variable(len(cols_q)); Kc = cp.Variable()
    ha, hb = [], []
    for t_, r in enumerate(rows_r):
        qs = [q for (rr, q) in pairs if rr == r]
        l2 = sum(wt[(r, q1)] * wt[(r, q2)] * X[I(q1, di), I(q2, di)] for q1 in qs for q2 in qs)
        hs = [Aa[t_] <= sum(wt[(r, q)] for q in qs) * qv(r, ci)] + [Aa[t_] <= l2 / (2 * float(th)) + float(th) / 2 * qv(r, ci) for th in THS]
        ha.append((r, qs, hs)); cons += hs
    for t_, q in enumerate(cols_q):
        rs = [r for (r, qq) in pairs if qq == q]
        l2 = sum(wt[(r1, q)] * wt[(r2, q)] * X[I(r1, ci), I(r2, ci)] for r1 in rs for r2 in rs)
        hs = [Ab[t_] <= sum(wt[(r, q)] for r in rs) * qv(q, di)] + [Ab[t_] <= l2 / (2 * float(th)) + float(th) / 2 * qv(q, di) for th in THS]
        hb.append((q, rs, hs)); cons += hs
    hk = [Kc <= W * full * sum(sum(wt[(rr, q)] for (rr, q) in pairs if rr == r) * qv(r, ci) for r in rows_r),
          Kc <= W * full * sum(sum(wt[(r, qq)] for (r, qq) in pairs if qq == q) * qv(q, di) for q in cols_q)]
    h3 = v[k_] >= kb * full * Z - gc * lc * cp.sum(Aa) - gd * ld * cp.sum(Ab) - Kc
    cons += [h0, h1, h3] + hk
    rec.append(dict(h0=h0, h1=h1, h3=h3, ha=ha, hb=hb, hk=hk))
T = E.T()
Q0c = Q0[np.ix_(IDX, IDX)]
obj = cp.Minimize(OBJ_SCALE * (float(T) + cp.trace(Q0c @ Xc) + cp.sum(v) / L**2))
TI = np.array([(p, q, r) for p in range(n) for q in range(p + 1, n) for r in range(q + 1, n)], dtype=np.int32)
SG = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
tri = []
state = {}

def solve():
    cc = list(cons) + [dist_con]
    tcon = None
    if tri:
        rows, cols, vals = [], [], []
        for k, (p, q, r, s1, s2, s3) in enumerate(tri):
            for (i, j, s) in ((p, q, s1), (q, r, s2), (p, r, s3)):
                rows += [k, k]; cols += [i + j * n, j + i * n]; vals += [s / 2, s / 2]
        Tm = sp.csr_matrix((vals, (rows, cols)), shape=(len(tri), n * n))
        tcon = Tm @ xv >= -1
        cc.append(tcon)
    pr = cp.Problem(obj, cc)
    if TIGHT and SOLVER == "CLARABEL":
        pr.solve(solver=SOLVER, tol_gap_abs=1e-12, tol_gap_rel=1e-12, tol_feas=1e-12, max_iter=400)
    else:
        pr.solve(solver=SOLVER)
    return pr, tcon

def _mu_full(muc):
    out = np.zeros(N); out[IDX] = muc; return out

def save(pr, tcon):
    pos = lambda h: float(max(0.0, np.atleast_1d(h.dual_value)[0]))
    cutc = []
    for C, H in zip(cuts, rec):
        ent = dict(typ=C["typ"], c=C["c"], d=C["d"], rho=[pos(H["h0"]), pos(H["h1"]), pos(H["h3"])],
                   ma={str(r): [pos(h) for h in hs] for (r, qs, hs) in H["ha"]},
                   mb={str(q): [pos(h) for h in hs] for (q, rs, hs) in H["hb"]},
                   mk=[pos(h) for h in H["hk"]])
        cutc.append(ent)
    nu = np.maximum(tcon.dual_value, 0) / OBJ_SCALE if tcon is not None else []
    cert = dict(eq=[a, b, c], spec=spec, P=[str(x) for x in P], THS=[str(t) for t in THS],
                mu=[float(x) / OBJ_SCALE for x in _mu_full(np.maximum(cons[0].dual_value, 0))],
                nu=[[int(IDX[t[0]]), int(IDX[t[1]]), int(IDX[t[2]]), int(t[3]), int(t[4]), int(t[5]), float(vv)] for t, vv in zip(tri, nu) if vv > 0],
                cuts=cutc, value=float(pr.value) / OBJ_SCALE, rad=str(RAD), pattern=PAT,
                zeta=float(max(0.0, float(np.atleast_1d(dist_con.dual_value)[0]))) / OBJ_SCALE)
    fn = f"certD_{a}_{b}_{c}_r{str(RAD).replace('/','-')}.json"
    json.dump(cert, open(fn, "w"))
    return fn

seen = set()
if seedcert:
    sc = json.load(open(seedcert))
    for (p_, q_, r_, s1, s2, s3, vv) in sc["nu"]:
        if CM[int(p_)] < 0 or CM[int(q_)] < 0 or CM[int(r_)] < 0: continue
        t_ = (int(CM[int(p_)]), int(CM[int(q_)]), int(CM[int(r_)]), int(s1), int(s2), int(s3))
        if vv > 1e-12 and t_ not in seen:
            seen.add(t_); tri.append(t_)
    print(f"seeded {len(tri)} triangles from {seedcert}", flush=True)
pr, tcon = solve()
fn0 = save(pr, tcon)
print(f"  zeta={float(np.atleast_1d(dist_con.dual_value)[0]) / OBJ_SCALE:.4e}  initial: F >= {pr.value/OBJ_SCALE:.10f}  M/n^2 >= {pr.value/OBJ_SCALE/4:.9f}  [{time.time()-t0:.0f}s] saved {fn0}", flush=True)
for rnd in range(maxrounds):
    Xv = Xc.value
    xa, xb, xc = Xv[TI[:, 0], TI[:, 1]], Xv[TI[:, 1], TI[:, 2]], Xv[TI[:, 0], TI[:, 2]]
    cand = []
    for (s1, s2, s3) in SG:
        val = s1 * xa + s2 * xb + s3 * xc + 1
        sel = np.nonzero(val < -1e-6)[0]
        cand += [(val[i], int(TI[i, 0]), int(TI[i, 1]), int(TI[i, 2]), s1, s2, s3) for i in sel]
    cand.sort()
    # prune inactive triangles (zero dual) to keep the SDP small; they are re-added if violated again
    if tcon is not None and PRUNE:
        dv = np.atleast_1d(tcon.dual_value)
        keep = [t for t, d in zip(tri, dv) if d > 1e-10]
        tri[:] = keep; seen.clear(); seen.update(keep)
    new = [t[1:] for t in cand if t[1:] not in seen][:batch]
    if not new:
        print("  converged", flush=True); break
    for t in new: seen.add(t)
    tri += new
    t1 = time.time(); pr, tcon = solve()
    fn = save(pr, tcon)
    print(f"  round {rnd}: viol={len(cand)} worst={cand[0][0]:.2e} total={len(tri)}  F >= {pr.value/OBJ_SCALE:.10f}  "
          f"(scaled run)  [{time.time()-t1:.0f}s] saved {fn}", flush=True)
    if cand[0][0] > -2e-4 and rnd >= 1: break
