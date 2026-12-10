"""First-order (KKT) structure of the ax+ay=z continuum problem at the conjectured optimum g*.
M(r,rho) = 1/2 - 2 int_0^1 R + iint_{s+t<=1} r r - int_0^1 rho(w)(w - 2R(w)) dw,   R(x) = int_0^x r, P(x) = int_0^x rho
dM/dq(s)   = 2(1-1/a) Lam(s),          Lam(s) = R(1-s) + P(1) - P(s) - (1-s)
dM/drho(w) = -(w - 2R(w)) + 2 Lam(a w) [a w <= 1]
local optimality at g* needs  Lam <= 0 where q*=1, Lam >= 0 where q*=0;  dM/drho <= 0 where rho*=1, >= 0 where rho*=0."""
from fractions import Fraction as F
from gstar import gstar, pieces, mono
import sys

def integ(st, x):
    tot = F(0)
    for (p, q, v) in pieces(st):
        if x <= p: break
        tot += v * (min(q, x) - p)
    return tot
def val(st, x):
    for (p, q, v) in pieces(st):
        if p <= x < q: return v
    return st[1][-1]
def check(a, verbose=False):
    D, r, rho, q = gstar(a)
    R = lambda x: integ(r, x); P = lambda x: integ(rho, x)
    Lam = lambda s: R(1 - s) + P(1) - P(s) - (1 - s)
    dRho = lambda w: -(w - 2 * R(w)) + (2 * Lam(a * w) if a * w <= 1 else 0)
    # formula check
    M2 = F(1, 2) - 2 * sum((p1 - p0) * (R(p0) + R(p1)) / 2 for (p0, p1, _) in pieces(r)) + sum(u * integ(r, 1 - (p0 + p1) / 2) * 0 for (p0, p1, u) in pieces(r))
    # kinks: images of breakpoints under s->1-s, s->s/a, s->a s
    K = set()
    for x in r[0] + rho[0] + q[0]:
        for y in (x, 1 - x, x / a, x * a, (1 - x)):
            if 0 <= y <= 1: K.add(y)
    K = sorted(K)
    worst_q, worst_r = None, None
    for p0, p1 in zip(K, K[1:]):
        for t in (F(1, 1000), F(1, 2), F(999, 1000)):
            s = p0 + (p1 - p0) * t
            lq = Lam(s) * (1 if val(q, s) == 0 else -1)          # must be >= 0
            lr = dRho(s) * (1 if val(rho, s) == 0 else -1)       # must be >= 0
            if worst_q is None or lq < worst_q[0]: worst_q = (lq, s)
            if worst_r is None or lr < worst_r[0]: worst_r = (lr, s)
    print(f"a={a}: min signed Lam = {float(worst_q[0]):+.3e} at s={float(worst_q[1]):.5f};  min signed dM/drho = {float(worst_r[0]):+.3e} at w={float(worst_r[1]):.5f}")
    if verbose:
        for x in K:
            print(f"   x={float(x):.5f}  Lam={float(Lam(x)):+.5f}  dRho={float(dRho(x)):+.5f}")
for a in range(1, 9):
    check(a, verbose=(len(sys.argv) > 1 and int(sys.argv[1]) == a))
