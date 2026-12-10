"""x + y = 2k z, k >= 2: symbolic value of the block colouring g (same on every residue class)
   + on [0,b1), - on [b1,b2), + on [b2,b3), - on [b3,1];  E = 2k(k^3+4k^2+k+1),
   b1 = (3k+1)/E, b2 = (2k^2+5k+1)/E, b3 = 2k(k^2+4k+1)/E.
For a colouring that ignores residues, the exact reduction (mono3) gives with a = 2k
   4c = 1/a + (1/a)(int_0^1 g)^2 + 2 J,   J = iint_{0 <= a t - s <= 1} g(s) g(t) = int_0^1 g(s) [Gam((s+1)/a) - Gam(s/a)] ds,
   Gam(x) = int_0^x g.   In units sigma = E s all kinks are polynomials in k; their order is the same for all k >= 2."""
import sympy as sp
k, x = sp.symbols("k x", positive=True)
a = 2 * k
E = 2 * k * (k**3 + 4 * k**2 + k + 1)
b1, b2, b3 = 3 * k + 1, 2 * k**2 + 5 * k + 1, 2 * k * (k**2 + 4 * k + 1)
P = [sp.Integer(0), b1, b2, 2 * k * b1, b3, 2 * k * b2, 2 * k * b3 - E, E]
t = sp.symbols("t", nonnegative=True)
for lo, hi in zip(P, P[1:]):
    gap = sp.Poly(sp.expand((hi - lo).subs(k, t + 2)), t)
    assert all(c >= 0 for c in gap.all_coeffs()) and gap.eval(0) > 0, (lo, hi, gap)
print("order of the 8 points verified for all k >= 2")
# g in sigma units: +1 [0,b1), -1 [b1,b2), +1 [b2,b3), -1 [b3,E]
gp = [(sp.Integer(0), b1, 1), (b1, b2, -1), (b2, b3, 1), (b3, E, -1)]
def Gam(y):
    """int_0^y g (sigma units) for y given as expression together with the piece index it lies in"""
    raise NotImplementedError
# Gamma as piecewise linear with pieces on [P_g[i], P_g[i+1]]
Gpieces = []; acc = sp.Integer(0)
for lo, hi, v in gp:
    Gpieces.append((lo, hi, acc + v * (x - lo))); acc = sp.expand(acc + v * (hi - lo))
total = acc  # int_0^E g
def nonneg(expr):
    """expr >= 0 for every real k >= 2: numerator and denominator, written in t = k - 2, have nonnegative coefficients"""
    num, den = sp.fraction(sp.together(sp.expand(expr)))
    pn = sp.Poly(sp.expand(num.subs(k, t + 2)), t); pdn = sp.Poly(sp.expand(den.subs(k, t + 2)), t)
    return all(c >= 0 for c in pn.all_coeffs()) and all(c >= 0 for c in pdn.all_coeffs()) and pdn.eval(0) > 0

def piece_at(pieces, y_lo, y_hi):
    """piece of a piecewise function valid on [y_lo, y_hi] (endpoints are known polynomials)"""
    for lo, hi, e in pieces:
        if sp.simplify((y_lo - lo).subs(k, 2)) >= 0 and sp.simplify((hi - y_hi).subs(k, 2)) >= 0 and nonneg(y_lo - lo) and nonneg(hi - y_hi):
            # check for all k >= 2 by the same positivity test
            for d in (y_lo - lo, hi - y_hi):
                assert nonneg(d), (d,)
            return e
    raise ValueError((y_lo, y_hi))
# J in sigma units: s = sigma/E; Gam((s+1)/a) with argument in sigma units = (sigma + E)/a, Gam(s/a) -> sigma/a.
J = 0
for lo, hi in zip(P, P[1:]):
    gv = piece_at([(l, h, sp.Integer(v)) for l, h, v in gp], lo, hi)
    # Gam(sigma/a): argument range [lo/a, hi/a]
    G1 = piece_at(Gpieces, lo / a, hi / a).subs(x, x / a)
    hi2 = sp.Min(E, (hi + E) / a)
    lo2 = (lo + E) / a
    # (sigma+E)/a <= E always since sigma <= E and a >= 2
    G2 = piece_at(Gpieces, lo2, (hi + E) / a).subs(x, (x + E) / a)
    J += sp.integrate(gv * (G2 - G1), (x, lo, hi))
J = J / E**2          # ds = dsigma/E and Gam in s-units = Gam_sigma / E
mean = total / E
c = sp.simplify(sp.Rational(1, 4) * (1 / a + mean**2 / a + 2 * J))
print("c(k) =", sp.factor(c))
print("c(k) - 1/(k(k^3+4k^2+k+1)) =", sp.simplify(c - 1 / (k * (k**3 + 4 * k**2 + k + 1))))
for kv in range(2, 8):
    print(2 * kv, c.subs(k, kv))
