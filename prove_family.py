#!/usr/bin/env python3
"""Complete (computer-assisted) proof that  inf F = F* = 4/(a^3 D(a))  for a x + a y = z, D(a) = 8a^3+4a^2-2a+1,
for one value of a, from two exact checks:
  (1) LOCAL LEMMA (local_lemma_a.py, exact rationals): every colouring within L1-mass r of +-g* has F >= F*;
  (2) FAR REGION (verifyD_a.py, exact rationals): an SDP dual certificate shows F >= F* for every colouring at
      L1-mass >= r from both g* and -g* (the certificate's distance constraint uses the same r).
Together: F(g) >= F* for every colouring g (g0 on [0,1], g1 = mean of the other classes on [0,1/a], values in [-1,1]),
hence M_a(n) >= n^2/(a^3 D) - O(n); the colouring g* gives the matching upper bound.
usage: python3 prove_family.py a certificate.json"""
import sys, json
from fractions import Fraction as F
from local_lemma_a import check
import verifyD_a

# local-lemma zones (units 1/(aD)), found by level_search.py and rounded to quarters
ZONES = {
    2: {"a": (F(21, 4), F(21, 4)), "b": (F(13, 2), F(13, 2)), "c": (F(21, 4), F(45, 2)), "d": (F(13, 2), F(0))},
    3: {"a": (F(69, 4), F(69, 4)), "b": (F(10), F(10)), "c": (F(69, 4), F(465, 4)), "d": (F(10), F(0))},
    4: {"a": (F(125, 4), F(125, 4)), "b": (F(47, 4), F(47, 4)), "c": (F(125, 4), F(1101, 4)), "d": (F(47, 4), F(0))},
}

def main(a, cert_path):
    D = 8 * a**3 + 4 * a**2 - 2 * a + 1
    Fstar = F(4, a**3 * D)
    print(f"=== a x + a y = z with a = {a}:  D = {D},  F* = {Fstar},  c* = F*/4 = 1/{a**3 * D}")
    print("(1) local lemma (exact):")
    r = check(a, ZONES[a], verbose=True)
    assert r is not None and r > 0, "local lemma failed"
    cert = json.load(open(cert_path))
    assert cert["eq"] == [a, a, 1], cert["eq"]
    assert F(cert["rad"]) == r, (cert["rad"], r)
    print(f"(2) far-region certificate {cert_path} (grid {cert['spec']}, distance r = {r}):")
    verifyD_a.main(cert_path)          # exits with code 1/2 if the certificate does not prove F >= F*
    print(f"THEOREM (a = {a}): every colouring has F >= {Fstar};  so  M_{a}(n) = n^2/{a**3 * D} + O(n)  "
          f"(ordered solutions of {a}x+{a}y=z), the upper bound coming from the block colouring g*.")

if __name__ == "__main__":
    main(int(sys.argv[1]), sys.argv[2])
