"""Choose local-lemma zones by a common level H of h (zone ends where h first reaches H), then binary-search H."""
import sys
from fractions import Fraction as F
from hfun_a import H
from local_lemma_a import check

def crossing(hf, kinks, c, sgn, level, lo, hi):
    """first y > 0 with hf(c + sgn*y) >= level, walking along kinks; None if not reached inside [lo, hi]."""
    pts = sorted([x for x in kinks if lo <= x <= hi and (x - c) * sgn > 0], key=lambda x: (x - c) * sgn)
    if sgn > 0 and hi not in pts: pts.append(hi)
    if sgn < 0 and lo not in pts: pts.append(lo)
    prev, hprev = c, hf(c)
    for x in pts:
        hx = hf(x)
        if hx >= level:
            # linear between prev and x
            t = (level - hprev) / (hx - hprev)
            return abs(prev + t * (x - prev) - c)
        prev, hprev = x, hx
    return None

def zones_for(a, level):
    Hh = H(a); ia = F(1, a); unit = F(1, a * Hh.D)
    K0, K1 = Hh.kinks()
    p1, p2 = Hh.B0; q = Hh.B1[0]
    spec = {"a": (0, p1), "b": (1, q), "c": (0, p2), "d": (1, ia)}
    hf = {0: Hh.h0, 1: Hh.h1}; kk = {0: K0, 1: K1}; dom = {0: (F(0), F(1)), 1: (F(0), ia)}
    R = {}
    for z, (g, c) in spec.items():
        l = crossing(hf[g], kk[g], c, -1, level, *dom[g])
        r = crossing(hf[g], kk[g], c, +1, level, *dom[g]) if z != "d" else F(0)
        if l is None or r is None: return None
        R[z] = (l / unit, r / unit)
    return R

def best_level(a, iters=40):
    lo, hi = F(0), F(1)
    best = None
    for _ in range(iters):
        mid = (lo + hi) / 2
        R = zones_for(a, mid)
        r = check(a, R) if R else None
        if r is not None:
            lo, best = mid, (mid, R, r)
        else:
            hi = mid
    return best

if __name__ == "__main__":
    for a in map(int, sys.argv[1:] or ["2", "3"]):
        b = best_level(a)
        if b is None:
            print(f"a={a}: no feasible level"); continue
        lev, R, r = b
        # round radii down to simple fractions (units 1/(aD)) keeping feasibility
        Rr = {k: (F(int(v[0] * 4), 4), F(int(v[1] * 4), 4)) for k, v in R.items()}
        rr = check(a, Rr)
        print(f"a={a}: level {float(lev):.6f} radius {float(r):.6f};  rounded zones {Rr} radius {rr} = {float(rr) if rr else None}")
        if rr: check(a, Rr, verbose=True)
