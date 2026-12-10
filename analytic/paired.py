"""Datskovsky pairing for ax+ay=z (continuum, x-scale).  For sigma in [0,1/2]:
   r-pair  (r(s), r(1-s)):        d^r = r(s)-r(1-s),  e^r = 1 - r(s) - r(1-s)
   rho~-pair (rho(1-s), rho(s)):   d^p = rho(1-s)-rho(s), e^p = 1 - rho(s) - rho(1-s)      (rho~(v) = rho(1-v))
   E^f(s) = int_s^{1/2} e^f.   Claimed identity:
   Mono = 1/2 - R(1-R)/2 - (R+P-2RP)/2 - int_0^{1/2} [ d^r (E^r + E^p) + d^p E^r ] ds,   R = int r, P = int rho."""
from fractions import Fraction as F
from gstar import gstar, pieces, mono
def val(st, x):
    for (p, q, v) in pieces(st):
        if p <= x < q: return v
    return st[1][-1]
def paired_mono(a, r, rho, K=4000):
    # exact for step functions: integrate on a common refinement (all breakpoints and their reflections)
    pts = set([F(0), F(1, 2)])
    for st in (r, rho):
        for x in st[0]:
            for y in (x, 1 - x):
                if 0 <= y <= F(1, 2): pts.add(y)
    pts = sorted(pts)
    R = sum((q - p) * v for (p, q, v) in pieces(r)); P = sum((q - p) * v for (p, q, v) in pieces(rho))
    # on each piece all four values are constant; E^f is linear
    segs = []
    for p0, p1 in zip(pts, pts[1:]):
        m = (p0 + p1) / 2
        r1, r2 = val(r, m), val(r, 1 - m); q1, q2 = val(rho, m), val(rho, 1 - m)
        segs.append((p0, p1, r1 - r2, 1 - r1 - r2, q2 - q1, 1 - q1 - q2))
    # E at segment starts (from the right end)
    tot = F(0); Er = F(0); Ep = F(0)
    for (p0, p1, dr, er, dp, ep) in reversed(segs):
        L = p1 - p0
        # on [p0,p1]: E(s) = E(p1) + e (p1 - s); integral of E over the segment = L E(p1) + e L^2/2
        intEr = L * Er + er * L * L / 2; intEp = L * Ep + ep * L * L / 2
        tot += dr * (intEr + intEp) + dp * intEr
        Er += er * L; Ep += ep * L
    return F(1, 2) - R * (1 - R) / 2 - (R + P - 2 * R * P) / 2 - tot
for a in (1, 2, 3, 4):
    D, r, rho, q = gstar(a)
    print(a, paired_mono(a, r, rho), mono(r, rho), paired_mono(a, r, rho) == mono(r, rho))
# random test
import random
rnd = random.Random(2)
for t in range(5):
    k = 7; bps = sorted(set([F(0), F(1)] + [F(rnd.randint(1, 99), 100) for _ in range(k)]))
    r = (bps, [F(rnd.randint(0, 4), 4) for _ in range(len(bps) - 1)])
    bps2 = sorted(set([F(0), F(1)] + [F(rnd.randint(1, 99), 100) for _ in range(k)]))
    rho = (bps2, [F(rnd.randint(0, 4), 4) for _ in range(len(bps2) - 1)])
    print("random", paired_mono(2, r, rho) == mono(r, rho))
