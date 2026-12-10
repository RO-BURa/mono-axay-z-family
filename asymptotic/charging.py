"""CHARGING INEQUALITY for ax+ay=z (units xi = a*s: summands xi in [0,a], sums om in [0,a]; coupled sums om <= 1
are coloured by the multiple at xi = a*om).  For a colouring (mu = multiples, q = non-multiples, r = mu/a + (1-1/a)q,
rho = sum colours) let  Jh = int_0^a [rho RR + (1-rho) BB](om) d om   (= a^2 * #mono/N^2).
(*)  Jh >= (1/a) int_0^{1/2} [ mu(z) RR(z/a) + 2(1-mu(z)) K(z) ] dz + 2(1-1/a) int_0^{1/2} (1-q(z)) K(z) dz,
     K(z) = int_{1/2+z}^1 (1-rho(om)) (1-r(om-z)) d om.
Ideal structure (RR(z/a) = z/a, K(z) = 1/2 - z) gives (1/a) int min(z/a, 1-2z) = 1/(4a(2a+1)),
i.e. #mono/N^2 >= 1/(8a^4+4a^3), versus the conjectured exact 1/(aD) = 1/(8a^4+4a^3-2a^2+a).
Numerical check on random and near-optimal colourings (grid step h)."""
import numpy as np, sys
def evaluate(a, mu, q, rho_free_opt=True, h=None, rho_mid=None):
    """mu, q: arrays on the summand grid [0,a) (step h).  Returns (Jh, rhs of (*))."""
    n = len(mu); h = a / n
    r = mu / a + (1 - 1/a) * q
    RR = np.convolve(r, r) * h; BB = np.convolve(1 - r, 1 - r) * h      # at om = (k+1) h, k = 0..2n-2
    om = (np.arange(2 * n - 1) + 1) * h
    sel = om <= a + 1e-12
    RR, BB, om = RR[sel], BB[sel], om[sel]
    # sum colours: om <= 1 -> multiple at a*om ; om > 1 -> optimal (min)
    idx = np.minimum((a * om / h).astype(int), n - 1)
    rho = np.where(om <= 1, mu[idx], (RR < BB).astype(float))
    if rho_mid is not None: rho = np.where((om > 0.5) & (om <= 1), rho_mid(om), rho)
    Jh = np.sum(rho * RR + (1 - rho) * BB) * h
    # rhs of (*)
    zs = (np.arange(int(0.5 / h)) + 0.5) * h
    muz = mu[(zs / h).astype(int)]; qz = q[(zs / h).astype(int)]
    def RRat(w):          # RR(w) by direct integration of r on [0,w]
        m = max(1, int(round(w / h)))
        rr = r[:m]
        return np.sum(rr * rr[::-1]) * h
    RRz = np.array([RRat(z / a) for z in zs])
    def Kat(z):
        oms = np.arange(0.5 + z, 1.0, h) + h / 2
        if len(oms) == 0: return 0.0
        ii = np.minimum((oms / h).astype(int), len(om) - 1)
        rhov = np.interp(oms, om, rho)
        rr = r[np.minimum(((oms - z) / h).astype(int), n - 1)]
        return np.sum((1 - rhov) * (1 - rr)) * h
    Kz = np.array([Kat(z) for z in zs])
    rhs = (1/a) * np.sum(muz * RRz + 2 * (1 - muz) * Kz) * h + 2 * (1 - 1/a) * np.sum((1 - qz) * Kz) * h
    return Jh, rhs
if __name__ == "__main__":
    a = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    n = int(a * 2 * a * 40)            # resolution 1/(80a) in xi-units (tiny scale 1/(2a) has 40 cells)
    h = a / n; xi = (np.arange(n) + 0.5) * h
    D = 8*a**3 + 4*a**2 - 2*a + 1
    al, be, ga = a * 4*a*a/D, a * (4*a*a + 2*a)/D, a * (D - 1)/D       # xi-units
    mu_g = ((xi < al) | (xi >= ga)).astype(float); q_g = (xi < be).astype(float)
    Jg, rg = evaluate(a, mu_g, q_g)
    print(f"a={a}: g*: Jh = {Jg:.6e} (a/D = {a/D:.6e});  rhs(*) = {rg:.6e};  ideal 1/(4a(2a+1)) = {1/(4*a*(2*a+1)):.6e}")
    rng = np.random.default_rng(0); worst = np.inf
    for t in range(40):
        if t % 2 == 0:                  # random piecewise colouring
            k = rng.integers(2, 9); bp = np.sort(rng.random(k)) * rng.choice([1.0, a]); vals = rng.random(k + 1)
            mu = (rng.random(n) < np.interp(xi, np.concatenate([[0], bp]), vals[:len(bp)+1])).astype(float)
            k2 = rng.integers(1, 6); bp2 = np.sort(rng.random(k2)) * rng.choice([1.0, a]); v2 = rng.integers(0, 2, k2 + 1)
            q = v2[np.searchsorted(bp2, xi)].astype(float)
        else:                           # perturbations of g*
            mu = mu_g.copy(); q = q_g.copy()
            for _ in range(rng.integers(1, 6)):
                c = rng.random() * rng.choice([1.0, 1.0, a]); w = rng.random() * 0.2
                sl = (xi > c) & (xi < c + w)
                if rng.random() < 0.5: mu[sl] = 1 - mu[sl]
                else: q[sl] = 1 - q[sl]
        J, rhs = evaluate(a, mu, q)
        worst = min(worst, J - rhs)
    print(f"   40 random/perturbed colourings: min (Jh - rhs) = {worst:+.3e}  (must be >= -discretisation error)")
