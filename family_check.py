"""For a x + a y = z: exact value of the conjectured optimal block colouring
   D = 8a^3 + 4a^2 - 2a + 1,  multiples of a: - + - at 4a/D, (8a^2+4a-2)/D ;  others: - + at (4a+2)/D
equals 1/(a^3 D) (= lim #mono/n^2), and small exact perturbations of the three breakpoints never lower it."""
from fractions import Fraction as Fr
from itertools import product
from mono3 import Eq
from family_opt import Fval

for a in range(2, 9):
    D = 8 * a**3 + 4 * a**2 - 2 * a + 1
    E = Eq(a, a, 1)
    p = [Fr(4 * a, D), Fr(8 * a * a + 4 * a - 2, D), Fr(4 * a + 2, D)]
    c0 = Fval(E, a, *p) / 4
    worst = None
    eps = Fr(1, 1000 * D)
    for d in product((-1, 0, 1), repeat=3):
        if d == (0, 0, 0):
            continue
        q = [p[i] + d[i] * eps for i in range(3)]
        diff = Fval(E, a, *q) / 4 - c0
        worst = diff if worst is None or diff < worst else worst
    print(f"a={a}: D={D}  value={c0}  equals 1/(a^3 D): {c0 == Fr(1, a**3 * D)}  "
          f"min change over 26 perturbations of size 1/(1000D): {float(worst):+.3e} (>= 0: {worst >= 0})", flush=True)
