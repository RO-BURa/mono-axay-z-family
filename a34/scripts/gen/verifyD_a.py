#!/usr/bin/env python3
"""Rigorous verifier for lower bounds on the minimum number of monochromatic solutions of a x + b y = c z
in 2-colourings of [n] (ordered solutions):   M(n) >= (L_F/4) n^2 - O(n).
F = T + (1/L^2) sum_types sum_{r,q} R(r,q) iint_reg g_r(s) g_q(t)  (see README for the reduction);
uncut cell pairs exact, cut pairs via B1 / B3 inequalities, SDP certificate with triangle inequalities.
FAR-REGION version: the certificate also carries zeta >= 0 for the constraint <w w^T, X> <= (|Omega|-2r)^2
(w_i = len_i g*_i on relevant cells), valid for every colouring at L1-distance >= r from both g* and -g*.
usage: python3 verifyD.py certD.json"""
import sys, json, math, time, random
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '.')
from mono3 import EqC
import gen_geom as gg
from verify_common import chol_float_proof, exact_proof

NORM_BITS = None
GAMMA_BITS = None

def main(path, return_assembly=False):
    t0 = time.time()
    cert = json.load(open(path))
    a, b, c = cert["eq"]
    E = EqC(a, b, c); L = E.L; K = E.K
    P = [F(x) for x in cert["P"]]; m = len(P) - 1
    assert P[0] == 0 and P[-1] == 1 and all(P[i] < P[i + 1] for i in range(m))
    THS = [F(x) for x in cert["THS"]]; assert all(t > 0 for t in THS)
    lens = [P[i + 1] - P[i] for i in range(m)]
    N = K * m
    I = lambda r, cell: r * m + cell
    Q = np.empty((N, N), dtype=object); Q[:, :] = F(0)
    def add(i, j, coef):
        if i == j: Q[i, i] += coef
        else:
            Q[i, j] += coef / 2; Q[j, i] += coef / 2
    C = F(0)
    D2 = 2 ** 64
    qz = lambda x: F(max(0, int(math.floor(float(x) * D2))), D2)
    def normalize(lst):
        if NORM_BITS is None:
            z = [qz(x) for x in lst]; t = sum(z)
            if t == 0:
                z = [F(0)] * len(z); z[0] = F(1); t = F(1)
            return [x / t for x in z]
        # dyadic completion: entries are multiples of 2^-NORM_BITS, nonnegative, summing to exactly 1
        zf = [max(0.0, float(x)) for x in lst]; t = sum(zf)
        if t == 0:
            zf = [1.0] + [0.0] * (len(zf) - 1); t = 1.0
        zf = [x / t for x in zf]
        k = max(range(len(zf)), key=lambda i: zf[i])
        D = 2 ** NORM_BITS
        out = [F(math.floor(x * D), D) for x in zf]
        out[k] = 1 - (sum(out) - out[k])
        assert all(x >= 0 for x in out) and sum(out) == 1
        return out
    certcuts = {(e["typ"], e["c"], e["d"]): e for e in cert["cuts"]}
    used = set()
    T = E.T()
    invL2 = F(1, L * L)
    for typ, D in E.types.items():
        R = D["W"]; hp = D["hp"]
        if R.sum() == 0:
            continue
        pairs = [(r, q) for r in range(K) for q in range(K) if R[r, q]]
        wt = {(r, q): int(R[r, q]) for (r, q) in pairs}
        nR = sum(wt.values())
        rows_r = sorted(set(r for r, q in pairs)); cols_q = sorted(set(q for r, q in pairs))
        nr = {r: sum(wt[(rr, q)] for (rr, q) in pairs if rr == r) for r in rows_r}
        nq = {q: sum(wt[(r, qq)] for (r, qq) in pairs if qq == q) for q in cols_q}
        for ci in range(m):
            for di in range(m):
                full = lens[ci] * lens[di]
                ar = E.area(typ, P[ci], P[ci + 1], P[di], P[di + 1])
                if ar == 0:
                    continue
                if ar == full:
                    for (r, q) in pairs:
                        add(I(r, ci), I(q, di), wt[(r, q)] * full * invL2)
                    continue
                key = (typ, ci, di)
                ent = certcuts.get(key); assert ent is not None, key
                used.add(key)
                Dd = gg.cut_data(hp, P[ci], P[ci + 1], P[di], P[di + 1])
                assert Dd["ar"] == ar
                kb, W, gc, gd = Dd["kb"], Dd["W"], Dd["gc"], Dd["gd"]
                if GAMMA_BITS is not None:      # round the bathtub constants UP (a larger gamma is still valid)
                    GD = 2 ** GAMMA_BITS
                    gc = F(-((-gc.numerator * GD) // gc.denominator), GD)
                    gd = F(-((-gd.numerator * GD) // gd.denominator), GD)
                    assert gc >= Dd["gc"] and gd >= Dd["gd"]
                rho = normalize(ent["rho"])
                w0, w1, w3 = (x * invL2 for x in rho)
                # B1_0 : -ar nR ; B1_1 : full Z - (full-ar) nR ; B3 : kb full Z - ...
                C -= w0 * ar * nR
                C -= w1 * (full - ar) * nR
                zc = (w1 + w3 * kb) * full
                for (r, q) in pairs:
                    add(I(r, ci), I(q, di), wt[(r, q)] * zc)
                if w3 == 0:
                    continue
                def sub_q(r, cell, coef):
                    nonlocal C
                    C -= coef; add(I(r, cell), I(r, cell), coef)
                def sub_l2(cls, cell, coef, wfun):
                    for x1 in cls:
                        for x2 in cls:
                            add(I(x1, cell), I(x2, cell), -coef * wfun(x1) * wfun(x2))
                for r in rows_r:
                    mu_ = normalize(ent["ma"][str(r)]); assert len(mu_) == len(THS) + 1
                    base = w3 * gc * lens[ci]
                    qs = [q for (rr, q) in pairs if rr == r]
                    sub_q(r, ci, base * mu_[0] * nr[r])
                    for j, th in enumerate(THS):
                        if mu_[j + 1] == 0: continue
                        sub_l2(qs, di, base * mu_[j + 1] / (2 * th), lambda q, r=r: wt[(r, q)])
                        sub_q(r, ci, base * mu_[j + 1] * th / 2)
                for q in cols_q:
                    mu_ = normalize(ent["mb"][str(q)]); assert len(mu_) == len(THS) + 1
                    base = w3 * gd * lens[di]
                    rs = [r for (r, qq) in pairs if qq == q]
                    sub_q(q, di, base * mu_[0] * nq[q])
                    for j, th in enumerate(THS):
                        if mu_[j + 1] == 0: continue
                        sub_l2(rs, ci, base * mu_[j + 1] / (2 * th), lambda r, q=q: wt[(r, q)])
                        sub_q(q, di, base * mu_[j + 1] * th / 2)
                kk = normalize(ent["mk"]); assert len(kk) == 2
                for r in rows_r:
                    sub_q(r, ci, w3 * kk[0] * W * full * nr[r])
                for q in cols_q:
                    sub_q(q, di, w3 * kk[1] * W * full * nq[q])
    assert used == set(certcuts.keys()), "certificate has unused cut entries"
    if return_assembly:
        return dict(E=E, P=P, m=m, K=K, N=N, Q=Q, C=C, T=T, lens=lens)
    print(f"{a}x+{b}y={c}z: grid m={m}, N={N}, cut terms={len(used)}; assembly {time.time()-t0:.0f}s", flush=True)
    # ---- sanity self-test: F(g) >= T + C + G^T Q G for random cell-constant +-1 colourings (exact)
    rnd = random.Random(1)
    for trial in range(3):
        vals = [[F(rnd.choice([-1, 1])) for _ in range(m)] for r in range(K)]
        Fv = E.F_step_groups(P, vals)
        G = [vals[i // m][i % m] for i in range(N)]
        qf = sum(Q[i, j] * G[i] * G[j] for i in range(N) for j in range(N) if Q[i, j] != 0)
        assert Fv >= T + C + qf, (trial, float(Fv), float(T + C + qf))
    print("self-test (F(g) >= T + C + G^T Q G on random colourings): OK")
    # ---- distance constraint data (recomputed exactly from the pattern)
    rel = [any(Q[i, j] != 0 for j in range(N)) for i in range(N)]
    for r_ in range(K):
        for i in range(m):
            want = not (r_ == 1 and P[i] >= F(1, a))          # Omega: g0 on [0,1], g1 on [0,1/a]
            assert rel[I(r_, i)] == want, ("relevance mismatch", r_, i)
    RAD = F(cert["rad"])
    pats = []
    for part in cert["pattern"].split("|"):
        sg, bp = part.split(";")
        pats.append(([int(x) for x in sg.split(",")], [F(x) for x in bp.split(",")] if bp else []))
    wex = [F(0)] * N
    for r_, (sg, bp) in enumerate(pats):
        for i in range(m):
            assert all(not (P[i] < x < P[i + 1]) for x in bp)
            j = sum(1 for x in bp if x < (P[i] + P[i + 1]) / 2)
            if rel[I(r_, i)]: wex[I(r_, i)] = lens[i] * sg[j]
    OMEGA = sum(abs(x) for x in wex); assert OMEGA == 1 + F(1, a)
    BOUND = (OMEGA - 2 * RAD) ** 2
    zeta = qz(cert["zeta"])
    gstar = [[F(pats[r_][0][sum(1 for x in pats[r_][1] if x < (P[i] + P[i + 1]) / 2)]) for i in range(m)] for r_ in range(K)]
    print(f"g* value F = {E.F_step_groups(P, gstar)};  r = {RAD};  (|Omega|-2r)^2 = {BOUND};  zeta = {float(zeta):.6e}")
    mu = [qz(x) for x in cert["mu"]]; assert len(mu) == N
    S = Q.copy()
    for i in range(N):
        if wex[i] == 0: continue
        for j in range(N):
            if wex[j] != 0: S[i, j] += zeta * wex[i] * wex[j]
    for i in range(N): S[i, i] += mu[i]
    snu = F(0)
    for (p, qq, r, s1, s2, s3, val) in cert["nu"]:
        v = qz(val)
        if v == 0: continue
        assert 0 <= p < qq < r < N and s1 * s2 * s3 == 1 and {s1, s2, s3} <= {-1, 1}
        snu += v
        for (i, j, s) in ((p, qq, s1), (qq, r, s2), (p, r, s3)):
            S[i, j] -= v * s / 2; S[j, i] -= v * s / 2
    scale = 1 / min(lens) ** 2
    # rows/columns of S that vanish identically (irrelevant variables) do not affect positive semidefiniteness:
    # S >= 0  iff  its principal submatrix on the remaining indices is >= 0.  Work on that submatrix.
    act = [i for i in range(N) if any(S[i, j] != 0 for j in range(N))]
    for i in range(N):
        if i not in act:
            assert all(S[i, j] == 0 and S[j, i] == 0 for j in range(N)) and mu[i] == 0
    NA = len(act)
    Ssc = np.empty((NA, NA), dtype=object)
    for ii, i in enumerate(act):
        for jj, j in enumerate(act):
            Ssc[ii, jj] = S[i, j] * scale
    Sf = np.array([[float(x) for x in row] for row in Ssc])
    wv_, V_ = np.linalg.eigh(Sf)
    lam = wv_[0]
    if lam > 1e-7:
        tau = F(lam / 4).limit_denominator(10 ** 12)          # already PD with margin: no shift needed
        ok1, low = chol_float_proof(Ssc, float(tau)); ok2, eb = exact_proof(Ssc, tau)
    else:
        # repair the (slightly infeasible) dual by a diagonal shift d >= 0 that is cheap in sum(d):
        # diag(d) >= sum_k need_k v_k v_k^T  when  d_i = sum_k need_k |v_ki| ||v_k||_1   (Cauchy-Schwarz),
        # which lifts every eigenvalue below delta to at least delta.  The shift enters the bound through mu.
        # Whatever d is, positive definiteness of the shifted matrix is then PROVEN exactly below.
        delta = max(1e-9, 1e-7 * float(np.max(np.abs(wv_))))
        d = np.zeros(NA)
        for k in range(NA):
            if wv_[k] < delta:
                need = 2.0 * (delta - wv_[k]); vk = np.abs(V_[:, k])
                d += need * vk * vk.sum()
        d += delta * 1e-3
        dq = [F(x).limit_denominator(10 ** 15) + F(1, 10 ** 15) for x in d]
        Str = Ssc.copy()
        for i in range(NA):
            Str[i, i] += dq[i]
        tau = F(delta / 4).limit_denominator(10 ** 15)
        ok1, low = chol_float_proof(Str, float(tau)); ok2, eb = exact_proof(Str, tau)
        cost_t = sum(dq) / scale
        # fall back to the uniform shift if the targeted one does not verify or is not cheaper
        eps = F(max(0.0, -lam) * 1.5 + 1e-9).limit_denominator(10 ** 12) + F(1, 10 ** 9)
        cost_u = NA * eps / scale
        if ok1 and ok2 and cost_t < cost_u:
            print(f"targeted diagonal repair: cost {float(cost_t):.3e} (uniform shift would cost {float(cost_u):.3e})")
            Ssc = Str
            for ii, i in enumerate(act): mu[i] += dq[ii] / scale
        else:
            for ii, i in enumerate(act):
                Ssc[ii, ii] += eps; mu[i] += eps / scale
            tau = eps / 8
            ok1, low = chol_float_proof(Ssc, float(tau)); ok2, eb = exact_proof(Ssc, tau)
    print(f"PSD check on the {NA} non-vanishing rows; lambda_min before repair {lam:.2e}; (a) float Cholesky PD={ok1}; (b) exact residual+Gershgorin PD={ok2}")
    if not (ok1 and ok2):
        print("FAILED"); sys.exit(1)
    LF = T + C - sum(mu) - snu - zeta * BOUND
    print(f"PROVEN on the far region (distance >= r from +-g*): F >= {float(LF):.12f}")
    D_ = 8 * a**3 + 4 * a**2 - 2 * a + 1; TGT = F(4, a**3 * D_) if (b == a and c == 1) else F(1, 154)
    print(f"   target F* = {TGT};  F_lower - F* = {float(LF - TGT):+.6e}")
    if LF >= TGT:
        print("FAR REGION: F >= F*  VERIFIED")
    else:
        print("FAR REGION: bound below F* -- NOT sufficient"); sys.exit(2)
    print(f"total {time.time()-t0:.0f}s")

if __name__ == "__main__":
    main(sys.argv[1])
