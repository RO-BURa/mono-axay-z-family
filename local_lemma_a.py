#!/usr/bin/env python3
"""LOCAL LEMMA for a x + a y = z (any a >= 2), exact rational verification.  Generalises local_lemma.py (a = 2).

Setting: g0 on [0,1] (multiples of a), g1 on [0,1/a] (mean of the other a-1 classes), values in [-1,1].
u = (g* - g)/2 (so u_i g_i* in [0,1]), masses m = int|u0| + int|u1|.  Exact identity (test_expansion_a.py):
   F(g) - F* = int h0|u0| + int h1|u1| + Q(u),   Q(u) = 4 [A(U,U) + 2 B(U,u0)],  U = u0/a + (a-1)u1/a,
   A kernel 1[s+t <= 1/a] (s,t in [0,1/a]),  B(U,v) = (1/a) iint 1[u >= a s] U(s) v(u).
Claim: if m <= r := h_far / c1 with c1 = 4 lam (2 lam + 4/a), lam = (a-1)/a, then F(g) >= F*.
Proof as for a = 2: zones Z_a=(g0,p1), Z_b=(g1,q), Z_c=(g0,p2), Z_d=(g1,1/a^-);
 (1) h >= h_far off the zones;  (2) h(beta +- y) >= kappa y in the zones => int_{Z_beta} h|u| >= kappa/2 U_beta^2;
 (3) kernels constant on zone x zone blocks => Q(u_N) = 4 [(U_a/a + lam U_b)^2 + (2/a)(U_a/a + lam U_b) U_c];
 (4) the 3x3 matrix of  sum kappa/2 U^2 + Q(u_N)  is positive definite;
 (5) |Q(u) - Q(u_N)| <= c1 m_N m_F + (c1/2) m_F^2   => E >= m_F (h_far - c1 m)."""
import sys
from fractions import Fraction as F
from hfun_a import H

def check(a, R, verbose=False):
    """R: dict zone -> (rho_left, rho_right) in units of 1/(a*D). Returns radius r or None."""
    Hh = H(a); ia = F(1, a); u = F(1, a * Hh.D)
    p1, p2 = Hh.B0; q = Hh.B1[0]
    Z = {"a": (0, p1, R["a"][0] * u, R["a"][1] * u, -1), "b": (1, q, R["b"][0] * u, R["b"][1] * u, -1),
         "c": (0, p2, R["c"][0] * u, R["c"][1] * u, +1), "d": (1, ia, R["d"][0] * u, F(0), +1)}
    hf = {0: Hh.h0, 1: Hh.h1}; dom = {0: (F(0), F(1)), 1: (F(0), ia)}
    K0, K1 = Hh.kinks(); kinks = {0: K0, 1: K1}
    iv = lambda z: (Z[z][0], Z[z][1] - Z[z][2], Z[z][1] + Z[z][3])
    for z in Z:
        g, lo, hi = iv(z)
        if not (dom[g][0] <= lo and hi <= dom[g][1]): return None
    for z1 in Z:
        for z2 in Z:
            if z1 < z2 and Z[z1][0] == Z[z2][0]:
                _, l1, h1 = iv(z1); _, l2, h2 = iv(z2)
                if not (h1 < l2 or h2 < l1): return None
    hfar = None
    for g in (0, 1):
        zs = sorted(iv(z)[1:] for z in Z if Z[z][0] == g)
        far, cur = [], dom[g][0]
        for (lo, hi) in zs:
            if cur < lo: far.append((cur, lo))
            cur = max(cur, hi)
        if cur < dom[g][1]: far.append((cur, dom[g][1]))
        for (lo, hi) in far:
            mn = min(hf[g](x) for x in [lo, hi] + [x for x in kinks[g] if lo < x < hi])
            hfar = mn if hfar is None else min(hfar, mn)
    kap = {}
    for z, (g, c, rl, rr, s) in Z.items():
        if hf[g](c) != 0: return None
        ks = []
        for (sgn, rho) in ((-1, rl), (1, rr)):
            if rho == 0: continue
            cand = [rho] + [abs(x - c) for x in kinks[g] if 0 < (x - c) * sgn <= rho]
            ks.append(min(hf[g](c + sgn * y) / y for y in cand))
        if not ks: return None
        kap[z] = min(ks)
    clip = lambda lo, hi: (lo, min(hi, ia)) if lo < ia else None
    def const_val(fun, i1, i2):
        vals = [fun(s, t) for s in i1 for t in i2]
        if all(v >= 0 for v in vals): return 1
        if all(v <= 0 for v in vals): return 0
        return None
    blockA, blockB = {}, {}
    for z1 in Z:
        for z2 in Z:
            g1_, l1, h1_ = iv(z1); g2, l2, h2 = iv(z2)
            i1, i2 = clip(l1, h1_), clip(l2, h2)
            if i1 and i2:
                v = const_val(lambda s, t: ia - s - t, i1, i2)
                if v is None: return None
                blockA[(z1, z2)] = v
            if i1 and g2 == 0:
                v = const_val(lambda s, t: t - a * s, i1, (l2, h2))
                if v is None: return None
                blockB[(z1, z2)] = v
    if {k for k, v in blockA.items() if v == 1} != {("a", "a"), ("a", "b"), ("b", "a"), ("b", "b")}: return None
    if {k for k, v in blockB.items() if v == 1} != {("a", "c"), ("b", "c")}: return None
    lam = F(a - 1, a)
    M = [[kap["a"] / 2 + F(4, a * a), F(4) * lam / a, F(4, a * a)],
         [F(4) * lam / a, kap["b"] / 2 + 4 * lam * lam, F(4) * lam / a],
         [F(4, a * a), F(4) * lam / a, kap["c"] / 2]]
    m1 = M[0][0]; m2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    m3 = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
          + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    if not (m1 > 0 and m2 > 0 and m3 > 0 and hfar > 0): return None
    c1 = 4 * lam * (2 * lam + F(4, a))
    r = hfar / c1
    if verbose:
        for z in Z:
            g, lo, hi = iv(z)
            print(f"  zone {z} (group {g}): [{lo}, {hi}] = [{float(lo):.5f},{float(hi):.5f}]  kappa = {kap[z]} = {float(kap[z]):.5f}")
        print(f"  h_far = {hfar} = {float(hfar):.6f};  M minors {float(m1):.4f} {float(m2):.4f} {float(m3):.6f};  c1 = {c1}")
        print(f"  radius r = h_far/c1 = {r} = {float(r):.6f}")
    return r

def search(a, R0, span=80, rounds=6):
    R = {k: list(v) for k, v in R0.items()}
    best = check(a, {k: tuple(v) for k, v in R.items()})
    for _ in range(rounds):
        improved = False
        for z in R:
            for side in (0, 1):
                if z == "d" and side == 1: continue
                for val in range(0, span + 1):
                    trial = {k: list(v) for k, v in R.items()}; trial[z][side] = val
                    r = check(a, {k: tuple(v) for k, v in trial.items()})
                    if r is not None and (best is None or r > best):
                        best, R, improved = r, trial, True
        if not improved: break
    return best, R

if __name__ == "__main__":
    a = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    # starting radii (units 1/(aD)); for a = 2 these are the radii of local_lemma.py (8/231 = 16/(2*77)*... scaled)
    R0 = {"a": (5, 5), "b": (5, 5), "c": (5, 20), "d": (5, 0)}
    best, R = search(a, R0, span=int(sys.argv[2]) if len(sys.argv) > 2 else 60)
    print(f"a = {a}: best radius {best} = {float(best) if best else None}  zones (units 1/(aD)): {R}")
    if best:
        check(a, {k: tuple(v) for k, v in R.items()}, verbose=True)
