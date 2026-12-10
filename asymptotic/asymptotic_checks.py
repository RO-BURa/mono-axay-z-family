"""Numerical checks for the proof of the asymptotic theorem (PROOF_ASYMPTOTIC.md), xi-units.

Model: summands xi in [0,a], mu = colour of multiples of a, q = colour of non-multiples,
r = mu/a + (1-1/a) q.  Sums om in [0,a]; om <= 1 is coloured mu(a*om) (coupled), om > 1 is free
(best colour, cost min(RR,BB)).  Jh = int_0^a cost = a^2 * M.

  check 1  identity RR - BB = 2Q - om                                  (exact, also on the grid)
  check 2  Lemma H (middle thresholds b in [d0, 1/2-d]): every step of the proof chain
  check 3  Lemma R (q almost red on [0,L], L in [a/16,a/8]): Jh >= (L/(8a^2)) M_A + N_A^2/a^2 >= 1/16384
  check 4  Lemma C closed form with measured e0: Jh >= max_B (B-5 e0(B))^2/(a(2a+1)),  40 e0 <= B
Usage: python3 asymptotic_checks.py [seed]
"""
import numpy as np, sys

def model(a, mu, q):
    n = len(mu); h = a / n
    r = mu / a + (1 - 1 / a) * q
    RR = np.convolve(r, r) * h; BB = np.convolve(1 - r, 1 - r) * h      # value at om = (k+1) h
    om = (np.arange(2 * n - 1) + 1) * h
    sel = om <= a + 1e-9
    RR, BB, om = RR[sel], BB[sel], om[sel]
    idx = np.minimum(np.floor(a * om / h + 1e-9).astype(int), n - 1)    # multiple at xi = a*om
    coupled = om <= 1 + 1e-9
    rho = np.where(coupled, mu[idx], (RR < BB).astype(float))
    cost = rho * RR + (1 - rho) * BB
    Q = np.cumsum(r)[:len(om)] * h                                       # Q(om) = int_0^om r
    return dict(n=n, h=h, r=r, RR=RR, BB=BB, om=om, cost=cost, Jh=cost.sum() * h, Q=Q,
                idx=idx, coupled=coupled, xi=(np.arange(n) + 0.5) * h)

def mass(f, xi, lo, hi, h):
    return f[(xi >= lo) & (xi < hi)].sum() * h

def blocks(rng, xi, lo, hi, kmax=6, p_red=None):
    """random 0/1 block function on [lo,hi)"""
    k = rng.integers(1, kmax + 1); bp = np.sort(lo + rng.random(k) * (hi - lo))
    v = (rng.random(k + 1) < (rng.random() if p_red is None else p_red)).astype(float)
    return v[np.searchsorted(bp, xi)]

# ---------------------------------------------------------------- check 1
def check_identity(rng):
    a = 7; n = 7 * 120
    mu = rng.random(n); q = rng.random(n)
    m = model(a, mu, q)
    return np.max(np.abs(m["RR"] - m["BB"] - (2 * m["Q"] - m["om"])))

# ---------------------------------------------------------------- check 2
def check_lemmaH(rng, a=10, K=200, trials=60, d0=0.05, d=0.05, eps=0.004):
    n = a * K; worst = np.inf; worst_chain = np.inf; minJ8 = np.inf; n_b1 = n_b2 = 0
    for t in range(trials):
        m0 = None
        xi = (np.arange(n) + 0.5) * (a / n); h = a / n
        b = d0 + rng.random() * (0.5 - d - d0)
        b = round(b / h) * h                              # align the threshold with the grid
        q = (xi < b).astype(float)
        for _ in range(rng.integers(0, 4)):             # flips of total length <= 2 eps inside [0,1]
            c = rng.random(); w = 2 * eps * rng.random() / 3
            sl = (xi > c) & (xi < c + w); q[sl] = 1 - q[sl]
        far = xi >= 1
        kind = t % 4
        if kind == 0:   q[far] = 0
        elif kind == 1: q[far] = blocks(rng, xi, 1, a)[far]
        elif kind == 2: q[far] = (xi[far] >= 1 + rng.random() * (a - 1)).astype(float)   # blue -> red later
        else:           q[far] = (rng.random(far.sum()) < 0.1 * rng.random()).astype(float)
        mkind = (t // 4) % 4
        if mkind == 0:   mu = blocks(rng, xi, 0, a)
        elif mkind == 1: mu = ((xi < b * rng.random()) | (xi > a * (2 * b + 0.05 * rng.random()))).astype(float)
        elif mkind == 2: mu = np.zeros(n)
        else:            mu = (rng.random(n) < rng.random()).astype(float)
        M = model(a, mu, q); r = M["r"]; om = M["om"]; RR = M["RR"]; Q = M["Q"]; cost = M["cost"]
        e2 = mass(1 - r, xi, 0, b, h); e1 = mass(r, xi, b, 1, h); e = max(e1, e2)
        eta = 4 * e; w0 = np.ceil((2 * b + eta) / h - 1e-9) * h      # omega_0 >= 2b + 4e, on the grid
        if w0 >= 1 - 1e-9: continue
        k0 = int(round(w0 / h)) - 1                                   # om[k0] = w0
        after = np.arange(len(om)) >= k0
        bad = after & (Q > om / 2 + 1e-12)
        k1 = int(np.argmax(bad)) if bad.any() else len(om)            # span = k0 .. k1-1  (inside U)
        w1 = om[k1] if k1 < len(om) else a
        span = np.zeros(len(om), bool); span[k0:k1] = True
        nu_c = 1 - mu[M["idx"]]
        cpl = M["coupled"] & span
        # (i) pointwise: cost >= RR on the span (U), and on coupled sums cost = RR + nu(a om)(om - 2Q)
        lhs = cost[span]; rhs = RR[span] + np.where(M["coupled"][span], nu_c[span] * (om[span] - 2 * Q[span]), 0)
        chain1 = np.min(lhs - rhs)
        LB_a = (RR[span].sum() + (nu_c[cpl] * (om[cpl] - 2 * Q[cpl])).sum()) * h
        # (ii) intermediate, exact on the grid: 2 sum_{xi_i<b} r_i * sum_{k in span} r_{k-i} h^2 + Y^2/2
        sb = np.where(xi < b - 1e-12)[0]
        cr = np.concatenate([[0], np.cumsum(r)])
        inner = np.array([cr[min(max(k1 - i, 0), len(r))] - cr[min(max(k0 - i, 0), len(r))] for i in sb])
        Y = nu_c[cpl].sum() * h
        LB_mid = 2 * np.sum(r[sb] * inner) * h * h + (Y * Y - Y * h) / 2      # discrete bathtub (Y^2 in the limit)
        J = M["Jh"]
        links = [J - LB_a, LB_a - LB_mid]
        # (iii) closed form, only when the hypotheses of Lemma H hold (with delta := 1/2 - b, delta_0 := b)
        mm = min(b, 0.5 - b - e); Ymax = 1 - w0 - b / a
        hyp = (e <= mm / 4) and (e <= b / 2) and (Ymax > 0)
        if hyp:
            if k1 < len(om):
                n_b1 += 1; LB_f = mm * mm - 2 * mm * e
            else:
                n_b2 += 1; LB_f = (Ymax / 2) * min(Ymax, 2 * (b - e))
            links.append(LB_mid - LB_f)
        worst = min(worst, *links)
        worst_chain = min(worst_chain, chain1)
        minJ8 = min(minJ8, 8 * a * a * J)
    return worst, worst_chain, minJ8, n_b1, n_b2

# ---------------------------------------------------------------- check 3
def check_allred(rng, a=16, K=400, trials=40, lam=1/32):
    n = a * K; h = a / n; xi = (np.arange(n) + 0.5) * h
    worst = np.inf; minJ = np.inf; minLB = np.inf
    for t in range(trials):
        L = a / 16 + rng.random() * a / 16
        q = np.zeros(n); q[xi < L] = 1
        for _ in range(rng.integers(0, 5)):              # blue noise in [1/16, L], total <= lam L
            c = 1 / 16 + rng.random() * (L - 1 / 16); w = lam * L * rng.random() / 4
            q[(xi > c) & (xi < c + w)] = 0
        q[xi >= L] = blocks(rng, xi, L, a)[xi >= L]
        pA = [0.0, 1.0, 0.5, rng.random()][t % 4]
        mu = blocks(rng, xi, 0, a)
        A = (xi >= L / 4) & (xi < L / 2)
        mu[A] = (rng.random(A.sum()) < pA).astype(float)
        M = model(a, mu, q)
        MA = mu[A].sum() * h; NA = (1 - mu[A]).sum() * h
        LB = (L / (8 * a * a)) * MA + NA * NA / (a * a)
        worst = min(worst, M["Jh"] - LB); minJ = min(minJ, M["Jh"]); minLB = min(minLB, LB)
    return worst, minJ, minLB

# ---------------------------------------------------------------- check 4
def gstar(a, n):
    D = 8 * a**3 + 4 * a**2 - 2 * a + 1; h = a / n; xi = (np.arange(n) + 0.5) * h
    al, be, ga = a * 4 * a * a / D, a * (4 * a * a + 2 * a) / D, a * (D - 1) / D
    return ((xi < al) | (xi >= ga)).astype(float), (xi < be).astype(float), D

def lemmaC_bound(a, M):
    r, xi, h = M["r"], M["xi"], M["h"]
    cb = np.concatenate([[0], np.cumsum(1 - r) * h]); cr = np.concatenate([[0], np.cumsum(r) * h])
    best = 0.0; bestB = None
    for B in np.arange(0.25, a / 4, 0.002):
        iB = int(round(B / h)); i2 = min(int(round(2 * B / h)), len(r))
        e0 = max(cb[iB], cr[i2] - cr[iB])
        if 40 * e0 <= B:
            v = (B - 5 * e0) ** 2 / (a * (2 * a + 1))
            if v > best: best, bestB = v, B
    return best, bestB

def check_lemmaC(rng, a, K, trials=20):
    n = a * K; h = a / n; xi = (np.arange(n) + 0.5) * h
    mu_g, q_g, D = gstar(a, n)
    Mg = model(a, mu_g, q_g); bg, Bg = lemmaC_bound(a, Mg)
    worst = Mg["Jh"] - bg
    for t in range(trials):
        mu = mu_g.copy(); q = q_g.copy()
        for _ in range(rng.integers(1, 5)):
            c = rng.random() * rng.choice([1.0, 1.0, a]); w = rng.random() * 0.1
            sl = (xi > c) & (xi < c + w)
            if rng.random() < 0.5: mu[sl] = 1 - mu[sl]
            else: q[sl] = 1 - q[sl]
        M = model(a, mu, q); bnd, _ = lemmaC_bound(a, M)
        worst = min(worst, M["Jh"] - bnd)
    return Mg["Jh"], a / D, bg, Bg, worst

if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rng = np.random.default_rng(seed)
    print(f"[1] identity  max|RR-BB-(2Q-om)| = {check_identity(rng):.2e}")
    for a in (10, 20):
        w, wc, j8, b1, b2 = check_lemmaH(rng, a=a, K=200)
        print(f"[2] Lemma H  a={a}: min over chain Jh>=LB_a>=LB_mid>=LB_closed = {w:+.3e};  min pointwise (cost - RR - bonus) = {wc:+.3e};"
              f"  branches b1/b2 = {b1}/{b2};  min 8a^2 Jh = {j8:.1f}  (>>1: middle thresholds are far from optimal)")
    w, mj, ml = check_allred(rng)
    print(f"[3] Lemma R  a=16: min(Jh - LB) = {w:+.3e};  min Jh = {mj:.3e};  min LB = {ml:.3e}  (claim LB >= 1/16384 = {1/16384:.3e})")
    for a, K in ((6, 400), (10, 300), (16, 200)):
        Jg, aD, bg, Bg, worst = check_lemmaC(rng, a, K)
        print(f"[4] Lemma C  a={a}: g*: Jh = {Jg:.5e} (a/D = {aD:.5e}), best closed-form bound {bg:.5e} at B = {Bg:.3f}"
              f"  (ratio {bg/Jg:.3f});  min(Jh - bound) over g* + 20 perturbations = {worst:+.3e}")
