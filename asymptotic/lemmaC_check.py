"""Structure-free form of the charging lemma at a general threshold B (xi-units):
  Jh >= (1/a) int_0^{B'} mu(z) RR(z/a) dz + int_B^{2B} min(RR(om), BBout(om)) d om,    (B'/a < B, 2B <= a)
  BBout(om) = 2 int_0^{om-B} (1-r(z))(1-r(om-z)) dz.
Under a red-first threshold at B the second integrand equals BBout on [B, 2B-kappa], which gives
  Jh >= (B-kappa-e0)^2 / (a(2a+1)).   Checked here on random / near-threshold colourings."""
import numpy as np, sys
def setup(a, mu, q):
    n = len(mu); h = a / n
    r = mu / a + (1 - 1/a) * q
    RR = np.convolve(r, r) * h; BB = np.convolve(1 - r, 1 - r) * h
    om = (np.arange(2 * n - 1) + 1) * h
    sel = om <= a + 1e-12
    RR, BB, om = RR[sel], BB[sel], om[sel]
    idx = np.minimum((a * om / h).astype(int), n - 1)
    rho = np.where(om <= 1, mu[idx], (RR < BB).astype(float))
    Jh = np.sum(rho * RR + (1 - rho) * BB) * h
    return n, h, r, RR, BB, om, Jh
def rhs(a, mu, q, B, Bp):
    n, h, r, RR, BB, om, Jh = setup(a, mu, q)
    zs = (np.arange(int(Bp / h)) + 0.5) * h
    def RRat(w):
        m = max(1, int(round(w / h))); rr = r[:m]; return np.sum(rr * rr[::-1]) * h
    t1 = (1/a) * np.sum(mu[(zs / h).astype(int)] * np.array([RRat(z / a) for z in zs])) * h
    oms = np.arange(B, 2 * B, h) + h / 2
    t2 = 0.0
    for w in oms:
        k = int(round((w - B) / h))
        zz = r[:k]; part = r[np.minimum(((w - (np.arange(k) + 0.5) * h) / h).astype(int), n - 1)]
        bbout = 2 * np.sum((1 - zz) * (1 - part)) * h
        rrw = np.interp(w, om, RR)
        t2 += min(rrw, bbout) * h
    return Jh, t1 + t2
a = int(sys.argv[1]) if len(sys.argv) > 1 else 6
n = a * 300; h = a / n; xi = (np.arange(n) + 0.5) * h
rng = np.random.default_rng(4); worst = np.inf; cnt = 0
for t in range(30):
    B = rng.choice([0.4, 0.5, 0.7, 1.0, 1.5]); Bp = B * rng.uniform(0.5, 1.0)
    kind = t % 3
    if kind == 0:
        q = (xi < B).astype(float); mu = (rng.random(n) < rng.random()).astype(float)
    elif kind == 1:
        k = rng.integers(2, 8); bp = np.sort(rng.random(k)) * rng.choice([2.0, a]); v = rng.integers(0, 2, k + 1)
        q = v[np.searchsorted(bp, xi)].astype(float); mu = (rng.random(n) < 0.5).astype(float)
    else:
        q = (xi < B).astype(float); mu = ((xi < B * rng.random()) | (xi > a * rng.random())).astype(float)
        sl = rng.random(n) < 0.03; q[sl] = 1 - q[sl]
    J, R = rhs(a, mu, q, B, Bp)
    worst = min(worst, J - R); cnt += 1
print(f"a={a}: {cnt} colourings, min (Jh - rhs) = {worst:+.3e}  (>= -discretisation error expected)")
