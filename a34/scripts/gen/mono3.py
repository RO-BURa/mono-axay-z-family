"""General tool: 2-colour monochromatic solutions of  a x + b y = c z  in [n]^3  (a,b,c >= 1).
   #mono = (1/4)[ T + S_xy + S_xz + S_yz ],  S_uv = sum over (u,v) of f_u f_v [the third variable is a
   valid integer in [n]].  With L = lcm(a,b,c) residue classes and class-wise local averages g_r:
   M(n)/n^2 -> (1/4) inf F,
   F = T/n^2 + sum_types (1/L^2) sum_{r,r'} R_type(r,r') iint_{region_type} g_r(s) g_r'(t) ds dt.
   types:  xy: z=(ax+by)/c        region a s + b t <= c          congruence a r + b r' = 0 (mod c)
           xz: y=(cz-ax)/b        region 0 <= c t - a s <= b     congruence c r' - a r = 0 (mod b)
           yz: x=(cz-by)/a        region 0 <= c t - b s <= a     congruence c r' - b r = 0 (mod a)
"""
from fractions import Fraction as F
from math import gcd
import numpy as np
from cont import rect_area

def lcm(*xs):
    out = 1
    for x in xs:
        out = out * x // gcd(out, x)
    return out

class Eq:
    def __init__(self, a, b, c):
        self.a, self.b, self.c = a, b, c
        self.L = L = lcm(a, b, c)
        # (alpha, beta, lo, hi): lo <= alpha s + beta t <= hi ; lo=None means no lower constraint
        self.types = {
            "xy": dict(hp=[(a, b, c)], R=np.array([[1 if (a * r + b * q) % c == 0 else 0 for q in range(L)] for r in range(L)])),
            "xz": dict(hp=[(-c, a, 0), (-a, c, b)][::-1] if False else [(a, -c, 0), (-a, c, b)],
                       R=np.array([[1 if (c * q - a * r) % b == 0 else 0 for q in range(L)] for r in range(L)])),
            "yz": dict(hp=[(b, -c, 0), (-b, c, a)],
                       R=np.array([[1 if (c * q - b * r) % a == 0 else 0 for q in range(L)] for r in range(L)])),
        }
        # half-planes are (p, q, k) meaning p s + q t <= k
        #  xz: a s - c t <= 0  and  -a s + c t <= b ;  yz analogous ; xy: a s + b t <= c

    def area(self, typ, x0, x1, y0, y1):
        return rect_area(x0, x1, y0, y1, self.types[typ]["hp"])

    def T(self):
        """T/n^2 = (1/L^2) sum_{r,r'} R_xy area(region_xy)."""
        Rxy = self.types["xy"]["R"]
        return F(int(Rxy.sum()), self.L ** 2) * self.area("xy", F(0), F(1), F(0), F(1))

    def F_step(self, P, vals):
        """exact F for step functions: vals[r][i] in [-1,1] (Fractions) on cell [P[i],P[i+1]]."""
        m = len(P) - 1
        tot = self.T()
        for typ, D in self.types.items():
            R = D["R"]
            for i in range(m):
                for j in range(m):
                    ar = self.area(typ, P[i], P[i + 1], P[j], P[j + 1])
                    if ar == 0:
                        continue
                    s = 0
                    for r in range(self.L):
                        for q in range(self.L):
                            if R[r, q]:
                                s += vals[r][i] * vals[q][j]
                    tot += ar * s / self.L ** 2
        return tot

    def matrix(self, P):
        """float symmetric matrix Qf (N=L*m) with F ~ T + G^T Qf G using cell-average areas (exact for
        step functions constant on cells)."""
        m = len(P) - 1; L = self.L; N = L * m
        Q = np.zeros((N, N))
        for typ, D in self.types.items():
            R = D["R"]
            for i in range(m):
                for j in range(m):
                    ar = float(self.area(typ, P[i], P[i + 1], P[j], P[j + 1]))
                    if ar == 0:
                        continue
                    for r in range(L):
                        for q in range(L):
                            if R[r, q]:
                                Q[r * m + i, q * m + j] += ar / L ** 2
        return (Q + Q.T) / 2

def mono_count(a, b, c, col):
    n = len(col) - 1; cnt = 0
    for x in range(1, n + 1):
        for y in range(1, n + 1):
            s = a * x + b * y
            if s % c == 0:
                z = s // c
                if 1 <= z <= n and col[x] == col[y] == col[z]:
                    cnt += 1
    return cnt


class EqC(Eq):
    """Eq with residue classes merged into groups that enter every term identically.
    Group average h_G = (1/|G|) sum_{r in G} g_r in [-1,1]; weights W_type[G,H] = |G||H| R(G,H)."""
    def __init__(self, a, b, c):
        super().__init__(a, b, c)
        L = self.L
        sig = []
        for r in range(L):
            sig.append(tuple(tuple(int(x) for x in D["R"][r, :]) + tuple(int(x) for x in D["R"][:, r])
                             for D in self.types.values()))
        groups = {}
        for r in range(L):
            groups.setdefault(sig[r], []).append(r)
        self.groups = list(groups.values())
        self.K = len(self.groups)
        for D in self.types.values():
            R = D["R"]
            Wt = np.zeros((self.K, self.K), dtype=np.int64)
            for gi, G in enumerate(self.groups):
                for hi, H in enumerate(self.groups):
                    vals = {int(R[r, q]) for r in G for q in H}
                    assert len(vals) == 1
                    Wt[gi, hi] = len(G) * len(H) * vals.pop()
            D["W"] = Wt

    def F_step_groups(self, P, hv):
        """exact F for group step functions hv[G][i]."""
        m = len(P) - 1
        tot = self.T()
        for typ, D in self.types.items():
            Wt = D["W"]
            for i in range(m):
                for j in range(m):
                    ar = self.area(typ, P[i], P[i + 1], P[j], P[j + 1])
                    if ar == 0:
                        continue
                    s = 0
                    for g in range(self.K):
                        for h in range(self.K):
                            if Wt[g, h]:
                                s += Wt[g, h] * hv[g][i] * hv[h][j]
                    tot += ar * s / self.L ** 2
        return tot
