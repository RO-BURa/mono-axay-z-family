"""Numerical sanity check of the local theorem: random feasible perturbations of g* with
||drho||_1 + (1-1/a)||dq||_1 <= 1/(3D) never go below M* = 1/(aD) (exact rational arithmetic)."""
import random
from fractions import Fraction as F
from gstar import gstar, pieces, mono, coupled_r
def perturb(st, rnd, budget, lo=F(0), hi=F(1)):
    """flip small intervals towards the opposite value, total L1 mass <= budget"""
    bps, vals = list(st[0]), list(st[1])
    used = F(0); out = st
    for _ in range(rnd.randint(1, 4)):
        # choose an interval near a breakpoint (adversarial) or anywhere
        if rnd.random() < 0.7:
            b = rnd.choice(bps[1:-1]) if len(bps) > 2 else F(1, 2)
            c = b + F(rnd.randint(-200, 200), 100000)
        else:
            c = F(rnd.randint(1, 9999), 10000)
        w = F(rnd.randint(1, 50), 100000)
        x0, x1 = max(F(0), c - w), min(F(1), c + w)
        if x1 <= x0: continue
        # new value on [x0,x1): move towards the other extreme by a random fraction
        frac = F(rnd.randint(1, 4), 4)
        nb = sorted(set(out[0] + [x0, x1]))
        nv = []
        for p, q in zip(nb, nb[1:]):
            v = next(vv for (pp, qq, vv) in pieces(out) if pp <= p < qq)
            if x0 <= p < x1:
                tgt = 1 - v if v in (0, 1) else v
                v2 = v + (tgt - v) * frac
                used += abs(v2 - v) * (q - p); v = v2
            nv.append(v)
        out = (nb, nv)
        if used > budget: return None, used
    return out, used
for a in (2, 3, 4):
    D, r, rho, q = gstar(a)
    Ms = F(1, a * D); budget = F(1, 3 * D); rnd = random.Random(a)
    worst = None; cnt = 0
    for trial in range(60):
        rho2, u1 = perturb(rho, rnd, budget / 2)
        q2, u2 = perturb(q, rnd, budget / 2)
        if rho2 is None or q2 is None: continue
        m = u1 + (1 - F(1, a)) * u2
        if m > budget: continue
        r2 = coupled_r(a, rho2, q2)
        M = mono(r2, rho2); cnt += 1
        d = M - Ms
        worst = d if worst is None or d < worst else worst
        assert d >= 0, ("local theorem violated", a, float(d))
    print(f"a={a}: {cnt} perturbations within the radius 1/(3D) = {float(budget):.2e}; min M - M* = {float(worst):.3e} (>= 0)")
