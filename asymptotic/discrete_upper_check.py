"""Discrete upper bound for the exact constant (Lean: Asym.DiscStar, Mmin_upper_exact).

[1] The discrete g* (Lean `colStar A t`): for m = D t, D = 8A^3 + 4A^2 - 2A + 1, the multiple A k is
    red iff k <= 4A^2 t or k > (D - 1) t, and the other integers of block k (= A(k-1)+1 .. Ak) are
    red iff k <= (4A^2 + 2A) t.  For n = A^2 D t we count the monochromatic solutions of
    A x + A y = z in [1, n] exactly and compare with n^2/(A^3 D): the Lean bound is <= n^2/(A^3 D) + 4n.
[2] The colouring used in the proof of Mmin_upper_exact for a general n (the first-half colouring
    for n <= 4 A^2 D, otherwise colStar with t = floor(n/(A^2 D)) + 1), against n^2/(A^3 D) + 7n.

Exact integer counts (numpy convolution of 0/1 arrays).  Usage: python3 discrete_upper_check.py
"""
from fractions import Fraction as Fr
import numpy as np
import random
import time


def Dn(A):
    return 8 * A ** 3 + 4 * A ** 2 - 2 * A + 1


def col_star(A, t):
    D = Dn(A)
    K1, K2, KB = 4 * A * A * t, (D - 1) * t, (4 * A * A + 2 * A) * t

    def col(x):
        if x % A == 0:
            k = x // A
            return k <= K1 or k > K2
        return x // A < KB
    return col


def col_half(A, n):
    # Lean `colHalf A n`: red on [1, n/(2A^2)] and on (n/A, n]
    def col(x):
        return 2 * A * A * x <= n or n < A * x
    return col


def mono(A, n, col):
    """#{(x, y, z) in [1, n]^3 : A x + A y = z, one colour}"""
    N = n // A
    if N < 2:
        return 0
    c = np.array([1 if col(x) else 0 for x in range(0, N + 1)], dtype=np.int64)
    red = c.copy(); red[0] = 0
    blue = 1 - c; blue[0] = 0
    rr = np.convolve(red, red)          # rr[s] = #{x + y = s, both red}
    bb = np.convolve(blue, blue)
    total = 0
    for s in range(2, N + 1):
        total += int(rr[s]) if col(A * s) else int(bb[s])
    return total


def part1():
    ok = True
    print("[1] the discrete g* for n = A^2 D t")
    for A, ts in [(2, (1, 2, 3, 4)), (3, (1, 2, 3)), (4, (1, 2)), (5, (1,)), (6, (1,))]:
        D = Dn(A)
        for t in ts:
            n = A * A * D * t
            M = mono(A, n, col_star(A, t))
            main = Fr(n * n, A ** 3 * D)
            diff = M - main
            good = M <= main + 4 * n
            ok &= good
            print(f"    A={A} t={t} n={n}: count = {M},  count - n^2/(A^3 D) = {diff}"
                  f"  (= -4A^2 t: {diff == -4 * A * A * t}),  <= n^2/(A^3 D) + 4n: {good}")
    return ok


def part2(seed=1, per_A=6):
    rng = random.Random(seed)
    ok = True
    print("[2] the colouring of the proof, general n, against n^2/(A^3 D) + 7n")
    for A in (2, 3, 4):
        D = Dn(A)
        N0 = A * A * D
        ns = sorted({rng.randrange(1, 4 * N0 + 1) for _ in range(per_A // 2)}
                    | {rng.randrange(4 * N0 + 1, 7 * N0) for _ in range(per_A // 2)} | {4 * N0, 4 * N0 + 1})
        for n in ns:
            if n <= 4 * N0:
                col, which = col_half(A, n), "first half"
            else:
                t = n // N0 + 1
                col, which = col_star(A, t), f"g*, t={t}"
            M = mono(A, n, col)
            bound = Fr(n * n, A ** 3 * D) + 7 * n
            good = M <= bound
            ok &= good
            print(f"    A={A} n={n} ({which}): count = {M}, bound = {float(bound):.1f}, ok: {good}")
    return ok


if __name__ == "__main__":
    t0 = time.time()
    ok = part1()
    ok &= part2()
    print("ALL OK" if ok else "SOMETHING FAILED", f"({time.time() - t0:.0f} s)")
