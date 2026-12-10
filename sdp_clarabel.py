"""FAR-REGION SDP for a x + b y = c z written directly for Clarabel (no cvxpy): much less memory, same model
and the same certificate format as sdp_family.py (so verifyD_a.py checks it unchanged).
Only the relevant cell variables enter the PSD matrix; triangle inequalities are added in rounds and pruned.
usage: python3 sdp_clarabel.py a b c GRIDSPEC RAD PATTERN [maxrounds] [batch] [seedcert]
env:   SDP_OBJ_SCALE (default 1), SDP_TOL (default 1e-9), SDP_MAXITER (default 300)"""
import sys, time, json, os, math
import numpy as np, scipy.sparse as sp
import clarabel
from fractions import Fraction as F
from mono3 import EqC
import gen_geom as gg

a, b, c = map(int, sys.argv[1:4]); spec = sys.argv[4]
RAD = F(sys.argv[5]); PAT = sys.argv[6]
maxrounds = int(sys.argv[7]) if len(sys.argv) > 7 else 6
batch = int(sys.argv[8]) if len(sys.argv) > 8 else 15000
seedcert = sys.argv[9] if len(sys.argv) > 9 else None
OBJ_SCALE = float(os.environ.get("SDP_OBJ_SCALE", "1"))
TOL = float(os.environ.get("SDP_TOL", "1e-9"))
MAXIT = int(os.environ.get("SDP_MAXITER", "300"))
THS = [F(1, 100), F(3, 100), F(1, 10), F(3, 10), F(1)]
E = EqC(a, b, c); L = E.L; K = E.K
P = gg.make_grid(spec); m = len(P) - 1
lens = [P[i + 1] - P[i] for i in range(m)]
N = K * m
I = lambda r, cell: r * m + cell
t0 = time.time()
Q0 = np.zeros((N, N)); cuts = []
for typ, D in E.types.items():
    R = D["W"]; hp = D["hp"]
    if R.sum() == 0: continue
    for ci in range(m):
        for di in range(m):
            full = lens[ci] * lens[di]
            ar = E.area(typ, P[ci], P[ci + 1], P[di], P[di + 1])
            if ar == 0: continue
            if ar == full:
                f = float(ar) / L**2
                for r in range(K):
                    for q in range(K):
                        if R[r, q]:
                            Q0[I(r, ci), I(q, di)] += f * R[r, q] / 2; Q0[I(q, di), I(r, ci)] += f * R[r, q] / 2
                continue
            Dd = gg.cut_data(hp, P[ci], P[ci + 1], P[di], P[di + 1]); Dd.update(typ=typ, c=ci, d=di); cuts.append(Dd)
rel = np.abs(Q0).sum(axis=1) > 0
for C_ in cuts:
    Rr = E.types[C_["typ"]]["W"]
    for r_ in range(K):
        for q_ in range(K):
            if Rr[r_, q_]: rel[I(r_, C_["c"])] = True; rel[I(q_, C_["d"])] = True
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
OMEGA = sum(abs(x) for x in wex); BOUND = (OMEGA - 2 * RAD) ** 2
wv = np.array([float(x) for x in wex])
IDX = np.nonzero(rel)[0]; n = len(IDX); CM = -np.ones(N, dtype=int); CM[IDX] = np.arange(n)
print(f"relevant vars {n}/{N}, |Omega| = {OMEGA}, RAD = {RAD}, bound (|Omega|-2RAD)^2 = {float(BOUND):.6f}")
print(f"{a}x+{b}y={c}z  {spec}: L={L}, m={m}, cut terms={len(cuts)} ({time.time()-t0:.0f}s)", flush=True)

# ---------------- variables: xs = svec(X) (Clarabel scaled upper-triangular, column-major), then v, then aux
nt = n * (n + 1) // 2
def sidx(i, j):
    if i > j: i, j = j, i
    return j * (j + 1) // 2 + i
S2 = math.sqrt(2.0)
def xcoef(i, j):
    """X_ij = coef * xs[sidx]"""
    return (sidx(i, j), 1.0 if i == j else 1.0 / S2)
nv_cut = len(cuts)
aux_layout = []          # per cut: (rows_r, cols_q, offset of Aa, offset of Ab, offset of Kc)
off = nt + nv_cut
cutinfo = []
for k_, C in enumerate(cuts):
    R = E.types[C["typ"]]["W"]
    pairs = [(r, q) for r in range(K) for q in range(K) if R[r, q]]
    rows_r = sorted(set(r for r, q in pairs)); cols_q = sorted(set(q for r, q in pairs))
    oA = off; off += len(rows_r); oB = off; off += len(cols_q); oK = off; off += 1
    cutinfo.append((pairs, rows_r, cols_q, oA, oB, oK))
nvar = off
# objective
q = np.zeros(nvar)
for i in range(n):
    for j in range(i, n):
        val = Q0[IDX[i], IDX[j]]
        if val == 0: continue
        s_, cf = xcoef(i, j)
        q[s_] += (val if i == j else 2 * val) * cf
q[nt:nt + nv_cut] = 1.0 / L**2
q *= OBJ_SCALE
const_obj = float(E.T())

# ---------------- fixed constraint rows (nonnegative cone: b - A x >= 0)
rows, cols, vals, rhs = [], [], [], []
tags = []                # what each row is, for dual extraction
def addrow(coefs, bval, tag):
    r = len(rhs)
    for (col, v) in coefs:
        if v != 0: rows.append(r); cols.append(col); vals.append(v)
    rhs.append(bval); tags.append(tag)
    return r
def Xterm(gi, gj, w=1.0):
    """coefficient list for w * X[gi, gj] (full indices)"""
    i, j = CM[gi], CM[gj]; assert i >= 0 and j >= 0
    s_, cf = xcoef(i, j)
    return [(s_, w * cf)]
# diag <= 1
diag_rows = [addrow([(sidx(i, i), 1.0)], 1.0, ("mu", i)) for i in range(n)]
# distance:  w^T X w <= BOUND
dco = {}
for i in range(n):
    for j in range(i, n):
        wi, wj = wv[IDX[i]], wv[IDX[j]]
        if wi == 0 or wj == 0: continue
        s_, cf = xcoef(i, j)
        dco[s_] = dco.get(s_, 0.0) + (wi * wj if i == j else 2 * wi * wj) * cf
dist_row = addrow(list(dco.items()), float(BOUND), ("zeta",))
# cut constraints
cut_rows = []
for k_, (C, (pairs, rows_r, cols_q, oA, oB, oK)) in enumerate(zip(cuts, cutinfo)):
    ci, di = C["c"], C["d"]; R = E.types[C["typ"]]["W"]
    lc, ld = float(lens[ci]), float(lens[di])
    full, ar, kb, W, gc, gd = (float(C[x]) for x in ("full", "ar", "kb", "W", "gc", "gd"))
    wt = {(r, qq): int(R[r, qq]) for (r, qq) in pairs}; nR = sum(wt.values())
    vk = nt + k_
    Zc = []
    for (r, qq) in pairs: Zc += Xterm(I(r, ci), I(qq, di), wt[(r, qq)])
    h0 = addrow([(vk, -1.0)], ar * nR, ("h0", k_))                                   # v >= -ar nR
    h1 = addrow([(s_, full * v) for s_, v in Zc] + [(vk, -1.0)], (full - ar) * nR, ("h1", k_))
    h3c = [(s_, kb * full * v) for s_, v in Zc] + [(vk, -1.0)]
    h3c += [(oA + t, -gc * lc) for t in range(len(rows_r))] + [(oB + t, -gd * ld) for t in range(len(cols_q))] + [(oK, -1.0)]
    h3 = addrow(h3c, 0.0, ("h3", k_))
    ma = {}
    for t_, r in enumerate(rows_r):
        qs = [qq for (rr, qq) in pairs if rr == r]
        sw = sum(wt[(r, qq)] for qq in qs)
        rr_ = [addrow([(oA + t_, 1.0)] + Xterm(I(r, ci), I(r, ci), sw), float(sw), ("ma", k_, r, 0))]
        for jt, th in enumerate(THS):
            th = float(th)
            co = [(oA + t_, 1.0)] + Xterm(I(r, ci), I(r, ci), th / 2)
            for q1 in qs:
                for q2 in qs:
                    co += Xterm(I(q1, di), I(q2, di), -wt[(r, q1)] * wt[(r, q2)] / (2 * th))
            rr_.append(addrow(co, th / 2, ("ma", k_, r, jt + 1)))
        ma[r] = rr_
    mb = {}
    for t_, qq in enumerate(cols_q):
        rs = [r for (r, q2) in pairs if q2 == qq]
        sw = sum(wt[(r, qq)] for r in rs)
        rr_ = [addrow([(oB + t_, 1.0)] + Xterm(I(qq, di), I(qq, di), sw), float(sw), ("mb", k_, qq, 0))]
        for jt, th in enumerate(THS):
            th = float(th)
            co = [(oB + t_, 1.0)] + Xterm(I(qq, di), I(qq, di), th / 2)
            for r1 in rs:
                for r2 in rs:
                    co += Xterm(I(r1, ci), I(r2, ci), -wt[(r1, qq)] * wt[(r2, qq)] / (2 * th))
            rr_.append(addrow(co, th / 2, ("mb", k_, qq, jt + 1)))
        mb[qq] = rr_
    nr = {r: sum(wt[(rr, q2)] for (rr, q2) in pairs if rr == r) for r in rows_r}
    nq = {q2: sum(wt[(r, qq)] for (r, qq) in pairs if qq == q2) for q2 in cols_q}
    co1 = [(oK, 1.0)]
    for r in rows_r: co1 += Xterm(I(r, ci), I(r, ci), W * full * nr[r])
    k1 = addrow(co1, W * full * sum(nr.values()), ("mk", k_, 0))
    co2 = [(oK, 1.0)]
    for q2 in cols_q: co2 += Xterm(I(q2, di), I(q2, di), W * full * nq[q2])
    k2 = addrow(co2, W * full * sum(nq.values()), ("mk", k_, 1))
    cut_rows.append(dict(h0=h0, h1=h1, h3=h3, ma=ma, mb=mb, mk=[k1, k2]))
NFIX = len(rhs)
A_fix = sp.csr_matrix((vals, (rows, cols)), shape=(NFIX, nvar))
b_fix = np.array(rhs)
# PSD block: -xs + s = 0, s in PSD triangle cone
A_psd = sp.hstack([-sp.identity(nt, format="csr"), sp.csr_matrix((nt, nvar - nt))], format="csr")
print(f"conic program: {nvar} variables, {NFIX} fixed rows, PSD dimension {n} ({time.time()-t0:.0f}s)", flush=True)

def tri_rows(tri):
    rr, cc, vv = [], [], []
    for k, (p, qq, r, s1, s2, s3) in enumerate(tri):
        for (i, j, s) in ((p, qq, s1), (qq, r, s2), (p, r, s3)):
            s_, cf = xcoef(i, j)
            rr.append(k); cc.append(s_); vv.append(-s * cf)       # -(s1 X_pq + ...) <= 1
    return sp.csr_matrix((vv, (rr, cc)), shape=(len(tri), nvar)), np.ones(len(tri))

def solve(tri):
    At, bt = tri_rows(tri)
    A = sp.vstack([A_fix, At, A_psd], format="csc")
    bb = np.concatenate([b_fix, bt, np.zeros(nt)])
    cones = [clarabel.NonnegativeConeT(NFIX + len(tri)), clarabel.PSDTriangleConeT(n)]
    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = MAXIT
    st.tol_gap_abs = TOL; st.tol_gap_rel = TOL; st.tol_feas = TOL
    Pm = sp.csc_matrix((nvar, nvar))
    solver = clarabel.DefaultSolver(Pm, q, A, bb, cones, st)
    sol = solver.solve()
    x = np.array(sol.x); z = np.array(sol.z)
    Xc = np.zeros((n, n))
    for i in range(n):
        for j in range(i, n):
            s_, cf = xcoef(i, j); Xc[i, j] = Xc[j, i] = x[s_] * cf
    val = const_obj + float(q @ x) / OBJ_SCALE
    return Xc, z, val, str(sol.status)

def save(tri, z, val):
    zz = np.maximum(z, 0) / OBJ_SCALE
    mu_c = np.array([zz[r] for r in diag_rows]); mu = np.zeros(N); mu[IDX] = mu_c
    cutc = []
    for C, Rw in zip(cuts, cut_rows):
        cutc.append(dict(typ=C["typ"], c=C["c"], d=C["d"], rho=[float(zz[Rw["h0"]]), float(zz[Rw["h1"]]), float(zz[Rw["h3"]])],
                         ma={str(r): [float(zz[x]) for x in lst] for r, lst in Rw["ma"].items()},
                         mb={str(qq): [float(zz[x]) for x in lst] for qq, lst in Rw["mb"].items()},
                         mk=[float(zz[x]) for x in Rw["mk"]]))
    nu = zz[NFIX:NFIX + len(tri)]
    cert = dict(eq=[a, b, c], spec=spec, P=[str(x) for x in P], THS=[str(t) for t in THS], mu=[float(x) for x in mu],
                nu=[[int(IDX[t[0]]), int(IDX[t[1]]), int(IDX[t[2]]), int(t[3]), int(t[4]), int(t[5]), float(v)]
                    for t, v in zip(tri, nu) if v > 0],
                cuts=cutc, value=float(val), rad=str(RAD), pattern=PAT, zeta=float(zz[dist_row]))
    fn = f"certD_{a}_{b}_{c}_r{str(RAD).replace('/', '-')}.json"
    json.dump(cert, open(fn, "w")); return fn

tri = []; seen = set()
if seedcert:
    sc = json.load(open(seedcert))
    Pold = [F(x) for x in sc["P"]]; mold = len(Pold) - 1
    if Pold == P:
        remap = lambda g: CM[g]
    else:
        # seed from a certificate on another grid: map each old (group, cell) to the new cell containing its midpoint
        import bisect
        def remap(g):
            r_, ci_ = divmod(g, mold)
            mid = (Pold[ci_] + Pold[ci_ + 1]) / 2
            cn = bisect.bisect_right(P, mid) - 1
            return CM[I(r_, cn)]
    for (p_, q_, r_, s1, s2, s3, vv) in sc["nu"]:
        if vv <= 1e-14: continue
        ip, iq, ir = remap(int(p_)), remap(int(q_)), remap(int(r_))
        if ip < 0 or iq < 0 or ir < 0 or len({ip, iq, ir}) < 3: continue
        trip = sorted([(ip, 0), (iq, 1), (ir, 2)])
        sgn = {(0, 1): int(s1), (1, 2): int(s2), (0, 2): int(s3)}
        (i0, k0), (i1, k1), (i2, k2) = trip
        g = lambda u, v: sgn[(min(u, v), max(u, v))]
        t_ = (int(i0), int(i1), int(i2), g(k0, k1), g(k1, k2), g(k0, k2))
        if t_ not in seen: seen.add(t_); tri.append(t_)
    print(f"seeded {len(tri)} triangles from {seedcert}" + ("" if Pold == P else " (remapped from another grid)"), flush=True)
TI = np.array([(p, qq, r) for p in range(n) for qq in range(p + 1, n) for r in range(qq + 1, n)], dtype=np.int32)
SG = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
for rnd in range(maxrounds + 1):
    t1 = time.time()
    Xv, z, val, status = solve(tri)
    fn = save(tri, z, val)
    np.save(fn.replace(".json", "_X.npy"), Xv); np.save(fn.replace(".json", "_IDX.npy"), IDX)
    print(f"  round {rnd}: triangles {len(tri)}  status {status}  F >= {val:.12f}  [{time.time()-t1:.0f}s] saved {fn}", flush=True)
    if rnd == maxrounds: break
    xa, xb, xc = Xv[TI[:, 0], TI[:, 1]], Xv[TI[:, 1], TI[:, 2]], Xv[TI[:, 0], TI[:, 2]]
    cand = []
    for (s1, s2, s3) in SG:
        vv = s1 * xa + s2 * xb + s3 * xc + 1
        sel = np.nonzero(vv < -1e-7)[0]
        cand += [(vv[i], int(TI[i, 0]), int(TI[i, 1]), int(TI[i, 2]), s1, s2, s3) for i in sel]
    cand.sort()
    # prune triangles that are slack and carry no dual weight
    nu = np.maximum(z[NFIX:NFIX + len(tri)], 0)
    numax = float(nu.max()) if len(nu) else 0.0
    keep = []
    for t, d in zip(tri, nu):
        p_, q_, r_, s1, s2, s3 = t
        if d > 1e-7 * numax or s1 * Xv[p_, q_] + s2 * Xv[q_, r_] + s3 * Xv[p_, r_] + 1 < 1e-5:
            keep.append(t)
    tri = keep; seen = set(tri)
    new = [t[1:] for t in cand if t[1:] not in seen][:batch]
    print(f"    violated {len(cand)} (worst {cand[0][0] if cand else 0:.2e}); kept {len(keep)}; adding {len(new)}", flush=True)
    if not new or (cand[0][0] > -2e-5 and rnd >= 1):
        print("  converged", flush=True); break
    tri += new; seen.update(new)
