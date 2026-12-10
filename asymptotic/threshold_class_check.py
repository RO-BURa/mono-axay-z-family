"""Check of the threshold-class bound (SECOND_ORDER.md, Proposition T).

Class: non-multiples coloured by a threshold, q = 1 on [0,B), 0 on [B,a]  (xi-units);
multiples mu on [0,a] and free sums rho on (1,a] arbitrary (here: random step functions,
fractional values allowed).  Exact rational arithmetic throughout.

Checked for every sample (B in [1/4, a/16]):
  (1) J >= LB_mid := Phi0[nu] - (2B/a^2) n0 - 2 m^2/a^2 + (R2/a^2)(B - 2 n1 - 2 m) + H(B)
        Phi0[nu] = (1/a^2) int_0^B mu t dt + (2/a) int_0^B nu (B-t) dt,  nu = 1 - mu,
        n0 = N(B/a), n1 = N(2B/a), m = N(B), N(t) = int_0^t nu,  R2 = int_B^2B mu,
        H(B) = 2 delta^2 (1-1/a)^2 (1-1/(2a))^2  if delta = 1/2 - B > 0, else 0
  (2) if m <= B/4:  LB_mid >= LB_closed := B^2/(a(2a+1)) - 2 m*^2 (1 + 2/(a-3/2))/a^2 + H(B),  m* = B/(2a+1)
  (3) 8a^2 LB_closed >= (2a/(2a+1))(1 - kappa_a) - 1/(4a^2(1-1/a)^2(1-1/(2a))^2),
        kappa_a = 2(1 + 2/(a-3/2))/(a(2a+1))
J is computed from the s-unit quadratic form M = 1/2 - Nxy - Nxz (as in second_order.py), J = a^2 M.
"""
import random
import sys
from fractions import Fraction as F
from second_order import tri_area, lt_area, b


def steps_eval(pcs, x):
    for (x0, x1, v) in pcs:
        if x0 <= x < x1:
            return v
    return pcs[-1][2]


def J_exact(a, B, mu, rhoL):
    """mu: pieces on [0,a] (xi); rhoL: pieces on [1,a] (xi-sums, free part); q = 1_[0,B)"""
    a = F(a)
    # x-range in s-units: s = xi/a
    bps = sorted(set([F(0), F(1), min(B / a, F(1))] + [x0 / a for (x0, _, _) in mu if x0 / a < 1]))
    r = []
    for p0, p1 in zip(bps, bps[1:]):
        m = (p0 + p1) / 2
        qv = F(1) if a * m < B else F(0)
        r.append((p0, p1, steps_eval(mu, a * m) / a + (1 - 1 / a) * qv))
    # z-colour in w-units: w <= 1/a -> mu(a^2 w); w > 1/a -> rhoL(a w)
    wb = sorted(set([F(0), 1 / a, F(1)] + [x0 / a**2 for (x0, _, _) in mu] + [x0 / a for (x0, _, _) in rhoL if x0 > 1]))
    rho = []
    for p0, p1 in zip(wb, wb[1:]):
        m = (p0 + p1) / 2
        v = steps_eval(mu, a * a * m) if m < 1 / a else steps_eval(rhoL, a * m)
        rho.append((p0, p1, v))
    Nxy = F(1, 2) * sum(b(u, v) * tri_area(p0, p1, q0, q1) for (p0, p1, u) in r for (q0, q1, v) in r)
    Nxz = sum(b(u, v) * lt_area(p0, p1, q0, q1) for (p0, p1, u) in r for (q0, q1, v) in rho)
    return a * a * (F(1, 2) - Nxy - Nxz)


def integral(pcs, lo, hi, weight=None):
    """int_lo^hi f(t) w(t) dt for a step function f; weight in {None, 't', ('B-t', B)}"""
    tot = F(0)
    for (x0, x1, v) in pcs:
        u0, u1 = max(x0, lo), min(x1, hi)
        if u1 <= u0:
            continue
        if weight is None:
            tot += v * (u1 - u0)
        elif weight == 't':
            tot += v * (u1 * u1 - u0 * u0) / 2
        else:
            Bv = weight[1]
            tot += v * (Bv * (u1 - u0) - (u1 * u1 - u0 * u0) / 2)
    return tot


def bounds(a, B, mu):
    a = F(a)
    nu = [(x0, x1, 1 - v) for (x0, x1, v) in mu]
    Phi0 = integral(mu, F(0), B, 't') / a**2 + 2 * integral(nu, F(0), B, ('B-t', B)) / a
    n0, n1, m = integral(nu, F(0), B / a), integral(nu, F(0), 2 * B / a), integral(nu, F(0), B)
    R2 = integral(mu, B, 2 * B)
    delta = F(1, 2) - B
    H = 2 * delta**2 * (1 - 1 / a)**2 * (1 - 1 / (2 * a))**2 if delta > 0 else F(0)
    mid = Phi0 - 2 * B * n0 / a**2 - 2 * m * m / a**2 + R2 * (B - 2 * n1 - 2 * m) / a**2 + H
    ms = B / (2 * a + 1)
    closed = B * B / (a * (2 * a + 1)) - 2 * ms * ms * (1 + 2 / (a - F(3, 2))) / a**2 + H
    kappa = 2 * (1 + 2 / (a - F(3, 2))) / (a * (2 * a + 1))
    final = (2 * a / (2 * a + 1)) * (1 - kappa) - 1 / (4 * a**2 * (1 - 1 / a)**2 * (1 - 1 / (2 * a))**2)
    return mid, closed, final, m


def rand_steps(rng, lo, hi, k, den, near=None, spread=None):
    pts = set()
    while len(pts) < k:
        if near is not None and rng.random() < 0.7:
            x = near + F(rng.randint(-den, den), den) * spread
        else:
            x = lo + (hi - lo) * F(rng.randint(1, den - 1), den)
        if lo < x < hi:
            pts.add(x)
    bps = [lo] + sorted(pts) + [hi]
    vals = [rng.choice([F(0), F(1), F(1), F(rng.randint(0, 8), 8)]) for _ in range(len(bps) - 1)]
    return [(bps[i], bps[i + 1], vals[i]) for i in range(len(vals))]


def gstar_like(a, B, t1, t2, t3):
    """multiples: red [0,t1), blue [t1,t3), red [t3,a];  B is the non-multiples threshold"""
    a = F(a)
    return [(F(0), t1, F(1)), (t1, t3, F(0)), (t3, a, F(1))]


def main(seed, nsamp):
    rng = random.Random(seed)
    worst = {}
    count = 0
    for a in [8, 16, 32, 64]:
        aF = F(a)
        D = 8 * a**3 + 4 * a**2 - 2 * a + 1
        # g* itself
        tests = [(F(4 * a**3 + 2 * a**2, D), gstar_like(a, None, F(4 * a**3, D), None, F(a * (D - 1), D)),
                  [(F(1), aF, F(1))], "g*")]
        for _ in range(nsamp):
            kind = rng.random()
            if kind < 0.35:      # near the optimal structure
                B = F(1, 2) + F(rng.randint(-60, 60), 4800)
                t1 = B - F(1, 4 * a) + F(rng.randint(-40, 40), 160 * a)
                t3 = aF - F(rng.randint(0, 40), 8 * a * a)
                mu = gstar_like(a, B, t1, None, t3)
                if rng.random() < 0.5:   # sprinkle defects
                    extra = rand_steps(rng, F(0), aF, 6, 4096, near=B, spread=F(1, 2 * a))
                    mu = [(x0, x1, v) for (x0, x1, v) in extra]
                tag = "near"
            elif kind < 0.7:
                B = F(1, 2) + F(rng.randint(-60, 200), 1600)
                mu = rand_steps(rng, F(0), aF, rng.randint(2, 12), 2048, near=B, spread=F(1, a))
                tag = "rand-near-B"
            else:
                B = F(1, 4) + (aF / 16 - F(1, 4)) * F(rng.randint(0, 1000), 1000)
                mu = rand_steps(rng, F(0), aF, rng.randint(1, 10), 512)
                tag = "rand"
            rhoL = rand_steps(rng, F(1), aF, rng.randint(1, 4), 256)
            if rng.random() < 0.5:
                rhoL = [(F(1), aF, F(1))]
            tests.append((B, mu, rhoL, tag))
        for (B, mu, rhoL, tag) in tests:
            if not (F(1, 4) <= B <= aF / 16):
                continue
            J = J_exact(a, B, mu, rhoL)
            mid, closed, final, m = bounds(a, B, mu)
            assert J >= mid, (a, B, tag, float(J), float(mid))
            if m <= B / 4:
                assert mid >= closed, (a, B, tag, float(mid), float(closed))
            assert 8 * aF**2 * closed >= final, (a, B, tag)
            count += 1
            key = (a, tag)
            slack = float(8 * aF**2 * (J - mid))
            worst[key] = min(worst.get(key, 9e9), slack)
            if tag == "g*":
                print(f"a={a:3d} g*: 8a^2 J = {float(8*aF**2*J):.9f} (= 8a^3/D: {J == aF / D})  "
                      f"8a^2 LB_mid = {float(8*aF**2*mid):.9f}  8a^2 LB_closed = {float(8*aF**2*closed):.9f}  final = {float(final):.9f}")
    print(f"\nseed {seed}: {count} colourings, all three inequalities hold")
    print("smallest slack 8a^2 (J - LB_mid) by (a, family):")
    for k in sorted(worst):
        print(f"   a={k[0]:3d} {k[1]:12s} {worst[k]:.3e}")


if __name__ == "__main__":
    for s in map(int, sys.argv[1:] or ["1"]):
        main(s, 300)
