"""x + y = 2k z (k >= 2): exact value of the conjectured block colouring (all residue classes alike)
   E = 2k(k^3 + 4k^2 + k + 1);  + on [0,b1), - on [b1,b2), + on [b2,b3), - on [b3,1]
   b1 = (3k+1)/E, b2 = (2k^2+5k+1)/E, b3 = 2k(k^2+4k+1)/E;   claimed value c = 2/E = 1/(k(k^3+4k^2+k+1))."""
from fractions import Fraction as Fr
from itertools import product
from mono3 import Eq
from opt_xyaz import Fval

for k in range(2, 7):
    a = 2 * k
    E_ = 2 * k * (k**3 + 4 * k**2 + k + 1)
    b = [Fr(3 * k + 1, E_), Fr(2 * k * k + 5 * k + 1, E_), Fr(2 * k * (k * k + 4 * k + 1), E_)]
    Eq_ = Eq(1, 1, a)
    c0 = Fval(Eq_, a, b) / 4
    eps = Fr(1, 1000 * E_)
    worst = min(Fval(Eq_, a, [b[i] + d[i] * eps for i in range(3)]) / 4 - c0
                for d in product((-1, 0, 1), repeat=3) if d != (0, 0, 0))
    print(f"x+y={a}z: value {c0}  == 2/E: {c0 == Fr(2, E_)}   min change under perturbation {float(worst):+.3e} (>=0: {worst >= 0})", flush=True)
