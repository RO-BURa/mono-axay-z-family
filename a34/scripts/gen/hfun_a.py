"""First variation h for a x + a y = z around the conjectured optimum (any a >= 2).
F = 4c = 1/(2a^2) + A(G,G) + 2 B(G,g0),   G = (1/a) g0 + ((a-1)/a) g1 on [0,1/a],
A(U,V) = iint_{s,t>=0, s+t<=1/a} U(s)V(t),   B(U,v) = (1/a) iint_{0<=s, as<=u<=1} U(s) v(u).
For g = g* - 2u  (u = (g*-g)/2, so u_i g_i* in [0,1]):
   F(g) - F* = int_0^1 h0 |u0| + int_0^{1/a} h1 |u1| + Q(u),   Q(u) = 4 [A(U,U) + 2 B(U,u0)],  U = (1/a)u0 + ((a-1)/a)u1
   h0(x) = -4 g0*(x) [ (1/a)(alpha(x)+phi(x)) 1[x<=1/a] + psi(x) ],   h1(x) = -4 ((a-1)/a) g1*(x) (alpha(x)+phi(x)),
   alpha(s) = int_0^{1/a-s} G*,  phi(s) = (1/a) int_{as}^1 g0*,  psi(u) = (1/a) int_0^{min(u/a,1/a)} G*."""
from fractions import Fraction as F

class H:
    def __init__(self, a):
        self.a = a
        D = 8 * a**3 + 4 * a**2 - 2 * a + 1
        self.D = D
        self.ia = F(1, a)
        self.B0 = [F(4 * a, D), F(8 * a * a + 4 * a - 2, D)]
        self.B1 = [F(4 * a + 2, D)]
        self.NG = self.B0 + self.B1

    def g0(self, x): return -1 if x < self.B0[0] else (1 if x < self.B0[1] else -1)
    def g1(self, x): return -1 if x < self.B1[0] else 1
    def G(self, x): return F(self.g0(x), self.a) + F((self.a - 1) * self.g1(x), self.a)

    @staticmethod
    def integ(f, lo, hi, nodes):
        if hi <= lo: return F(0)
        pts = sorted({lo, hi} | {p for p in nodes if lo < p < hi})
        return sum(f((p + q) / 2) * (q - p) for p, q in zip(pts, pts[1:]))

    def alpha(self, s): return self.integ(self.G, F(0), self.ia - s, self.NG)
    def phi(self, s): return self.integ(self.g0, self.a * s, F(1), self.B0) / self.a
    def psi(self, u): return self.integ(self.G, F(0), min(u / self.a, self.ia), self.NG) / self.a
    def h1(self, x): return -4 * F(self.a - 1, self.a) * self.g1(x) * (self.alpha(x) + self.phi(x))
    def h0(self, x):
        inner = (self.alpha(x) + self.phi(x)) / self.a if x <= self.ia else F(0)
        return -4 * self.g0(x) * (inner + self.psi(x))

    def kinks(self):
        a, ia = self.a, self.ia
        K0 = set(self.B0) | {ia, F(1)}
        K1 = set(self.B1) | {ia}
        for p in self.NG: K0.add(ia - p); K1.add(ia - p)          # alpha
        for p in self.B0: K0.add(p / a); K1.add(p / a)            # phi: a s = node
        for p in self.NG: K0.add(a * p)                           # psi: u/a = node
        K0 = sorted(x for x in K0 if 0 <= x <= 1); K1 = sorted(x for x in K1 if 0 <= x <= ia)
        return sorted(set([F(0)] + K0 + [F(1)])), sorted(set([F(0)] + K1 + [ia]))

if __name__ == "__main__":
    import sys
    a = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    Hh = H(a)
    K0, K1 = Hh.kinks()
    print(f"a={a} D={Hh.D}  B0={Hh.B0}  B1={Hh.B1}")
    print("h0 at kinks:", [(str(x), str(Hh.h0(x))) for x in K0])
    print("h1 at kinks:", [(str(x), str(Hh.h1(x))) for x in K1])
