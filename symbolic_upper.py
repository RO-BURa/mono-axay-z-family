"""Symbolic value, for every integer a >= 2, of the block colouring of a x + a y = z
   D = 8a^3 + 4a^2 - 2a + 1;  multiples of a: - + - with jumps at 4a/D, (8a^2+4a-2)/D;  others: - + at (4a+2)/D.
Continuum value (exact reduction, mono3/EqC):
   c = (1/4) [ 1/(2a^2) + A + 2B ],  A = iint_{s,t>=0, s+t<=1/a} G(s)G(t),  B = iint_{s+t<=1/a} G(s) g0(a(s+t)),
   G = (1/a) g0 + ((a-1)/a) g1 on [0,1/a]  (mean colour near sn).
In the coordinate sigma = a D s in [0, D] every jump of every piecewise function is a polynomial in a, and for a >= 2
they are ordered
   0 < 1 < 4a < 4a^2 < 4a^2+2a < 8a^2+4a-2 < 8a^3-4a+1 < 8a^3-2a+1 < D-1 < D          (checked below),
so c is one rational function of a on a >= 2. We show c = 1/(a^3 D)."""
import sympy as sp

a, x = sp.symbols("a x", positive=True)
D = 8 * a**3 + 4 * a**2 - 2 * a + 1
P = [sp.Integer(0), sp.Integer(1), 4 * a, 4 * a**2, 4 * a**2 + 2 * a, 8 * a**2 + 4 * a - 2,
     8 * a**3 - 4 * a + 1, 8 * a**3 - 2 * a + 1, D - 1, D]

# ordering for all a >= 2: each gap, written in b = a - 2 >= 0, has nonnegative coefficients and a positive constant
b = sp.symbols("b", nonnegative=True)
for lo, hi in zip(P, P[1:]):
    gap = sp.Poly(sp.expand((hi - lo).subs(a, b + 2)), b)
    assert all(cf >= 0 for cf in gap.all_coeffs()) and gap.eval(0) > 0, (lo, hi, gap)
print("ordering of the 10 points verified for all a >= 2")

def rank(pt):
    for i, p in enumerate(P):
        if sp.expand(pt - p) == 0:
            return i
    raise ValueError(pt)

# piecewise functions of sigma on [0, D]: list of (rank_lo, rank_hi, expression in x)
Gs = [(0, rank(4 * a**2), sp.Integer(-1)), (rank(4 * a**2), rank(4 * a**2 + 2 * a), (2 - a) / a),
      (rank(4 * a**2 + 2 * a), rank(D - 1), sp.Integer(1)), (rank(D - 1), rank(D), (a - 2) / a)]

def val(pw, i):
    """expression of piecewise pw on the elementary interval (P[i], P[i+1])"""
    for lo, hi, e in pw:
        if lo <= i < hi:
            return e
    raise ValueError(i)

def integrate(pw_list, scale):
    """integral over sigma in [0, D] of the product of the given piecewise functions (exact)."""
    tot = 0
    for i in range(len(P) - 1):
        f = 1
        for pw in pw_list:
            f *= val(pw, i)
        tot += sp.integrate(f, (x, P[i], P[i + 1]))
    return sp.simplify(tot * scale)

# Lambda(xi) = int_0^xi G(sigma) dsigma  (in sigma units) as piecewise linear; alpha(sigma) = Lambda(D - sigma)
def Lam_at(y):
    """Lambda evaluated at y (an expression), piece chosen by the elementary interval containing y."""
    return None

# build Lambda pieces explicitly
lam_pieces = []
acc = sp.Integer(0)
for lo, hi, e in Gs:
    lam_pieces.append((P[lo], P[hi], acc + e * (x - P[lo])))
    acc = sp.expand(acc + e * (P[hi] - P[lo]))
# alpha(sigma) = Lambda(D - sigma): jump points of Lambda at y = P[k] correspond to sigma = D - P[k]
alpha = []
for (ylo, yhi, e) in lam_pieces:
    slo, shi = D - yhi, D - ylo
    alpha.append((rank(slo), rank(shi), e.subs(x, D - x)))
# Phi0(omega) = int_omega^{aD} g0, g0 in omega units: -1 [0,4a^2), +1 [4a^2, D-1), -1 [D-1, aD]
def g0_int(lo, hi, v):
    return v * (hi - lo)
tot_after_Dm1 = -(a * D - (D - 1))          # int_{D-1}^{aD} g0
tot_mid = (D - 1) - 4 * a**2                # int_{4a^2}^{D-1} g0
# Phi0 at omega = a*sigma; omega breakpoints 4a^2, D-1 <-> sigma = 4a, (D-1)/a = 8a^2+4a-2
phi = [(0, rank(4 * a), (-(4 * a**2 - a * x)) + tot_mid + tot_after_Dm1),     # omega < 4a^2
       (rank(4 * a), rank(8 * a**2 + 4 * a - 2), ((D - 1) - a * x) + tot_after_Dm1),   # 4a^2 <= omega < D-1
       (rank(8 * a**2 + 4 * a - 2), rank(D), -(a * D - a * x))]                      # omega >= D-1
# A = int_0^{1/a} G(s) alpha(s) ds ; s = sigma/(aD): ds = dsigma/(aD); alpha in s-units = Lambda/(aD)
A = integrate([Gs, alpha], 1 / (a * D) ** 2)
# B = (1/a) int_0^{1/a} G(s) Phi0(as) ds ; Phi0 in u-units = Phi/(aD) (omega = aD u)
B = integrate([Gs, phi], 1 / (a * (a * D) ** 2))
c = sp.simplify(sp.Rational(1, 4) * (1 / (2 * a**2) + A + 2 * B))
print("c(a) =", sp.factor(c))
print("c(a) - 1/(a^3 D) =", sp.simplify(c - 1 / (a**3 * D)))
for av in range(2, 9):
    print(av, c.subs(a, av), sp.Rational(1, av**3 * D.subs(a, av)))
