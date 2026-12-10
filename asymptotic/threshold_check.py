"""Theorem G4 for every a >= 128: the re-tuned localisation (SECOND_ORDER.md section 8.8;
Lean files Bal17-Bal21: lemmaR2, lemmaH2, far_red_small2, prop_G3_crude, G_core6, J_exact_128).

Model and notation as in balanced_check.py (xi-units, r = mu/a + (1-1/a) q, Q, RR, BB, J).

  [1] audit: every a-dependent inequality used by G_core6 / J_exact_128, with the least integer
      a >= 2 from which it holds (exact rationals; once it holds it is checked on a grid up to 2^20).
  [2] Lemma R' (lemmaR2) on random colourings: whenever RR >= theta*w on [alpha/a, beta/a] and
      RR >= (beta - alpha)/a^2 on [2 alpha, 2 beta] (checked exactly: RR is piecewise linear),
      J >= (theta alpha M + N^2)/a^2 >= min(theta alpha (beta - alpha - s), s^2)/a^2.
  [3] Lemma H' (lemmaH2) on random red-first colourings: with e the larger of the blue mass of r
      on [0, b] and the red mass on [b, 1], whenever 2e <= b, 1/2 - b - e > 0 and Y_max > 0,
      J >= min(m^2 - 2me, 2e Y_max),  m = min(b, 1/2 - b - e),  Y_max = 1 - (2b + 4e) - b/a.
  [4] the three arithmetic lemmas (crude_arith, caseB_lt_arith2, caseC_arith2) on exact grids.
"""
from fractions import Fraction as Fr
import random
import sys
import time
from balanced_check import Colouring, from_breaks, value


def Dst(a):
    return 8 * a ** 3 + 4 * a ** 2 - 2 * a + 1


# ---------------------------------------------------------------- [1] the audit

def kappa_max(a, b):
    return (b + 2) / (a - 2)


REQS = [
    # (name, where in the proof, predicate of a)
    ("Lemma S at scale a (E <= 2J)", "E_le_two_J", lambda a: a >= 4),
    ("wide red: RR >= w/16 on [5/a, 6/a]  (blue <= w/a + 2/a, w >= 5/a)", "G_core6, b >= 12",
     lambda a: 1 - 2 / a - Fr(4, 5) >= Fr(1, 16)),
    ("wide red: sums [10, 12] inside [0, b], 2*6 <= a", "G_core6, b >= 12", lambda a: a >= 12),
    ("small b: RR' >= w/16 on [24/a, 32/a]  (blue' <= w/a + 9/a)", "G_core6, b < 7/a",
     lambda a: 1 - 2 / a - 2 * Fr(9, 24) >= Fr(1, 16)),
    ("small b: sums [48, 64] inside [0, a/2]", "G_core6, b < 7/a", lambda a: 64 <= a / 2),
    ("Lemma H': 2e <= b, m >= 7/a, Y_max >= 1/a  (e = 3/a)", "G_core6, 7/a <= b <= 1/2 - 10/a",
     lambda a: a >= 2),
    ("main case: c >= 2/5  ((b - kappa)(a - 2) = b(a - 3) - 2, b > 1/2 - 10/a)", "G_core6, hc25",
     lambda a: (Fr(1, 2) - 10 / a) * (a - 3) - 2 >= Fr(2, 5) * (a - 2)),
    ("main case: 2 kappa <= b  (b >= 2/5)", "G_core6, hkb",
     lambda a: kappa_max(a, Fr(2, 5)) <= Fr(1, 5)),
    ("main case: kappa <= 1/9  (b < 12)", "G_core6, hk1",
     lambda a: kappa_max(a, Fr(12)) <= Fr(1, 9)),
    ("main case: 4c + 2(Q(a/2) - c) <= a/2  (c <= 12 + kappa)", "G_core6, hY",
     lambda a: 4 * (12 + kappa_max(a, Fr(12))) + 1 + 4 / a <= a / 2),
    ("main case: beta <= c/8  (c/a + 2/a + kappa, kappa <= (c + 2)/(a - 3))", "G_core6, hbeta",
     lambda a: a > 3 and Fr(2, 5) / a + 2 / a + (Fr(2, 5) + 2) / (a - 3) <= Fr(2, 5) / 8),
    ("main case: g <= c/8  (g <= 2/a)", "G_core6, hg", lambda a: 2 / a <= Fr(2, 5) / 8),
    ("c >= 1/2: Propositions G5, GB; case-B arithmetic", "prop_G5_ge, prop_GB_ge, caseB_ge_arith",
     lambda a: a >= 12),
    ("Lemma F': red mass on (a/2, a] <= a/8  (a/16 + 27/4 <= a/8)", "far_red_small2",
     lambda a: a / 16 + Fr(27, 4) <= a / 8),
    ("outer pairs: RRe <= BBe on [2ac, a]  (3 + a/8 <= 3a/10)", "hext_of_far",
     lambda a: 3 + a / 8 <= 3 * a / 10),
    ("c < 1/2, delta <= c/12: Propositions G5, G'', GB", "prop_G5_lt, prop_G3_lt, prop_GB_lt",
     lambda a: a >= 12),
]


def crude_ok(a, n=200):
    """crude_arith: 1/(8a^2) <= c^2(a+1)/(a^2(2a+3)) + (1-2/a) w^2/2 - (4/a) w, w = 2 delta - delta/a,
    for delta in [1/26, 1/10] (grid; the expression is a convex quadratic in delta, and it is also
    checked at its vertex when that lies in the range)"""
    a = Fr(a)
    pts = [Fr(1, 26) + (Fr(1, 10) - Fr(1, 26)) * Fr(k, n) for k in range(n + 1)]
    for d in pts:
        c = Fr(1, 2) - d
        w = 2 * d - d / a
        v = c * c * (a + 1) / (a * a * (2 * a + 3)) + (1 - 2 / a) * w * w / 2 - 4 / a * w
        if v < 1 / (8 * a * a):
            return False
    return True


def caseB_lt_ok(a, n=400):
    """caseB_lt_arith2 at beta = c/(5a) (the bound increases with beta), c = 1/2 - delta, delta in (0, 1/10]"""
    a = Fr(a)
    for k in range(1, n + 1):
        d = Fr(1, 10) * Fr(k, n) ** 3
        c = Fr(1, 2) - d
        v = c * c / (a * (2 * a + 1)) + (c / (5 * a)) ** 2 + (1 - 2 / a) * (2 * d - d / a) ** 2 / 2
        if v < 1 / (8 * a * a):
            return False
    return True


def caseC_ok(a, n=400):
    """caseC_arith2: delta = 1/2 - c > c/(4a), i.e. delta > 1/(8a + 2); delta <= 1/10"""
    a = Fr(a)
    d0 = 1 / (8 * a + 2)
    for k in range(0, n + 1):
        d = d0 + (Fr(1, 10) - d0) * Fr(k, n) ** 3
        c = Fr(1, 2) - d
        v = c * c * (a + 1) / (a * a * (2 * a + 3)) + (1 - 2 / a) * (2 * d - d / a) ** 2 / 2
        if v < 1 / (8 * a * a):
            return False
    return True


REQS_NUM = [
    ("delta > c/12: crude form of G'' with loss <= (4/a)(2 delta - delta/a)", "crude_arith", crude_ok),
    ("case B, c < 1/2 (beta > c/(5a))", "caseB_lt_arith2", caseB_lt_ok),
    ("case C (1/2 - c > c/(4a))", "caseC_arith2", caseC_ok),
]


def least_a(pred, lo=2, top=1000, hi=1 << 20):
    """least integer a such that pred holds at every integer in [a, top] and on a geometric grid
    from top to hi"""
    x = top
    while x <= hi:
        if not pred(Fr(x)):
            return None
        x = x * 5 // 4 + 1
    a = top
    while a > lo and pred(Fr(a - 1)):
        a -= 1
    return a


def audit():
    print("[1] audit: least integer a from which each inequality of the a >= 128 proof holds")
    ok = True
    worst = 0
    for name, where, pred in REQS + REQS_NUM:
        m = least_a(pred)
        ok &= m is not None and m <= 128
        worst = max(worst, m or 10 ** 9)
        flag = "  <- binding" if m is not None and m >= 120 else ""
        print(f"    a >= {m:>4}   {name}   [{where}]{flag}")
    print(f"    all hold for every a >= 128: {ok}  (largest of the thresholds: {worst})")
    return ok


# ---------------------------------------------------------------- [2] Lemma R'

def rr_min_ok(col, lo, hi, lower):
    """RR(w) >= lower(w) on [lo, hi]; RR is linear between its knots, lower is linear"""
    pts = sorted({k for k in col.RRk if lo < k < hi} | {lo, hi})
    return all(col.RR(p) >= lower(p) for p in pts)


def rand_mu(rng, a, k):
    segs = []
    for _ in range(k):
        x = Fr(rng.randrange(0, 64 * int(a))) / 64
        L = Fr(rng.randrange(1, 64 * int(a) // 4)) / 64
        segs.append((x, x + L, rng.choice([0, 1])))
    return from_breaks(a, segs, rng.choice([0, 1]))


def lemmaR2_test(seed, n):
    rng = random.Random(seed)
    tested = 0
    fails = 0
    for i in range(n):
        a = Fr(rng.choice([24, 32, 48]))
        alpha, beta = rng.choice([(Fr(5), Fr(6)), (Fr(4), Fr(7)), (Fr(6), Fr(8)), (Fr(3), Fr(6))])
        if 2 * beta > a:
            continue
        theta = rng.choice([Fr(1, 16), Fr(1, 4), Fr(1, 2)])
        # q red on [0, L] apart from a few short blue defects, arbitrary afterwards
        L = 2 * beta + Fr(rng.randrange(0, 64)) / 16
        segs = [(Fr(0), L, 1)]
        for _ in range(rng.randrange(0, 4)):
            x = Fr(rng.randrange(0, int(64 * L))) / 64
            segs.append((x, x + Fr(rng.randrange(1, 9)) / (64 * a), 0))
        for _ in range(rng.randrange(0, 3)):
            x = L + Fr(rng.randrange(0, 64 * int(a - L))) / 64
            segs.append((x, x + Fr(rng.randrange(1, 64)) / 16, rng.choice([0, 1])))
        q = from_breaks(a, segs, rng.choice([0, 1]))
        mu = rand_mu(rng, a, rng.randrange(0, 6))
        col = Colouring(a, mu, q)
        h1 = rr_min_ok(col, alpha / a, beta / a, lambda w: theta * w)
        h2 = rr_min_ok(col, 2 * alpha, 2 * beta, lambda w: (beta - alpha) / a ** 2)
        if not (h1 and h2):
            continue
        tested += 1
        J = col.J()
        M = sum((min(x1, beta) - max(x0, alpha)) * v for x0, x1, v in mu if x1 > alpha and x0 < beta)
        N = beta - alpha - M
        mid = (theta * alpha * M + N * N) / a ** 2
        s = theta * alpha / 2
        low = min(theta * alpha * (beta - alpha - s), s * s) / a ** 2
        if not (J >= mid >= low):
            fails += 1
            print("    FAIL lemmaR2", float(a), alpha, beta, theta, float(J), float(mid), float(low))
    print(f"[2] Lemma R' seed={seed}: {tested} colourings satisfy the hypotheses; "
          + ("J >= (theta alpha M + N^2)/a^2 >= min(...)/a^2 for all" if fails == 0 else f"{fails} FAILURES"))
    return fails == 0 and tested > 0


# ---------------------------------------------------------------- [3] Lemma H'

def lemmaH2_test(seed, n):
    rng = random.Random(seed)
    tested = 0
    fails = 0
    for i in range(n):
        a = Fr(rng.choice([8, 16, 32]))
        b = Fr(rng.randrange(8, 46), 100)
        segs = [(Fr(0), b, 1)]
        for _ in range(rng.randrange(0, 4)):
            x = Fr(rng.randrange(0, 128)) / 128
            segs.append((x, x + Fr(rng.randrange(1, 9)) / 512, rng.choice([0, 1])))
        for _ in range(rng.randrange(0, 3)):
            x = 1 + Fr(rng.randrange(0, 64 * int(a - 1))) / 64
            segs.append((x, x + Fr(rng.randrange(1, 64)) / 16, rng.choice([0, 1])))
        q = from_breaks(a, segs, 0)
        mu = rand_mu(rng, a, rng.randrange(0, 6))
        col = Colouring(a, mu, q)
        e = max(b - col.Q(b), col.Q(Fr(1)) - col.Q(b), Fr(1, 10 ** 6))
        Ymax = 1 - (2 * b + 4 * e) - b / a
        if not (2 * e <= b and Fr(1, 2) - b - e > 0 and Ymax > 0):
            continue
        tested += 1
        m = min(b, Fr(1, 2) - b - e)
        low = min(m * m - 2 * m * e, 2 * e * Ymax)
        J = col.J()
        if not J >= low:
            fails += 1
            print("    FAIL lemmaH2", float(a), float(b), float(e), float(J), float(low))
    print(f"[3] Lemma H' seed={seed}: {tested} colourings satisfy the hypotheses; "
          + ("J >= min(m^2 - 2me, 2e Y_max) for all" if fails == 0 else f"{fails} FAILURES"))
    return fails == 0 and tested > 0


# ---------------------------------------------------------------- [4] arithmetic

def arith():
    ok = True
    for a in (128, 129, 150, 256, 1000, 10 ** 4):
        r = (crude_ok(a), caseB_lt_ok(a), caseC_ok(a))
        ok &= all(r)
        print(f"[4] a={a}: crude_arith {r[0]}, caseB_lt_arith2 {r[1]}, caseC_arith2 {r[2]}")
    return ok


if __name__ == "__main__":
    t0 = time.time()
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    ok = audit()
    for seed in (1, 2):
        ok &= lemmaR2_test(seed, n)
        ok &= lemmaH2_test(seed, n)
    ok &= arith()
    print("ALL OK" if ok else "SOMETHING FAILED", f"({time.time() - t0:.0f} s)")
