"""Export the far-region certificate for ax+ay=z (a=3,4) as exact Lean data.
Assembly = verifyD_a.py's, with dyadic multipliers (NORM_BITS=32) and bathtub constants rounded up
(GAMMA_BITS=30).  The quadratic form is restricted to the active indices (rows of Q that are not zero).
Everything is scaled to integers.  The script re-checks in exact arithmetic the conditions the Lean
file checks."""
import sys, json, math
sys.set_int_max_str_digits(10 ** 7)
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'gen'))
from fractions import Fraction as F
from math import lcm
import numpy as np
import verifyD_a as V
V.NORM_BITS = 32
V.GAMMA_BITS = 30

path, out, ns = sys.argv[1], sys.argv[2], sys.argv[3]
A = V.main(path, return_assembly=True)
P, m, K, N, Q, C, T, lens, E = (A[k] for k in ("P", "m", "K", "N", "Q", "C", "T", "lens", "E"))
cert = json.load(open(path))
a = cert["eq"][0]
D2 = 2 ** 64
qz = lambda x: F(max(0, int(math.floor(float(x) * D2))), D2)
I = lambda r, cell: r * m + cell
act = [i for i in range(N) if any(Q[i, j] != 0 for j in range(N))]
NA = len(act); pos = {i: k for k, i in enumerate(act)}
RAD = F(cert["rad"])
pats = []
for part in cert["pattern"].split("|"):
    sg, bp = part.split(";")
    pats.append(([int(x) for x in sg.split(",")], [F(x) for x in bp.split(",")] if bp else []))
w = [F(0)] * N
for r_, (sg, bp) in enumerate(pats):
    for i in range(m):
        j = sum(1 for x in bp if x < (P[i] + P[i + 1]) / 2)
        if I(r_, i) in pos: w[I(r_, i)] = lens[i] * sg[j]
OMEGA = sum(abs(x) for x in w); assert OMEGA == 1 + F(1, a)
BOUND = (OMEGA - 2 * RAD) ** 2
zeta = qz(cert["zeta"])
mu = [qz(x) for x in cert["mu"]]
tris = [(pos[p], pos[q], pos[r], s1, s2, s3, qz(val)) for (p, q, r, s1, s2, s3, val) in cert["nu"] if qz(val) > 0]
assert all(i in pos or mu[i] == 0 for i in range(N))
muA = [mu[i] for i in act]; wA = [w[i] for i in act]
QA = [[F(Q[i, j]) for j in act] for i in act]
# check: Q is zero outside act
assert all(Q[i, j] == 0 for i in range(N) for j in range(N) if not (i in pos and j in pos))

def build_S(muA):
    S = [[QA[i][j] + (muA[i] if i == j else 0) + zeta * (wA[i] * wA[j]) for j in range(NA)] for i in range(NA)]
    for (p, q, r, s1, s2, s3, v) in tris:
        for (x, y, sg) in ((p, q, s1), (q, p, s1), (q, r, s2), (r, q, s2), (p, r, s3), (r, p, s3)):
            S[x][y] -= v * F(sg, 2)
    return S

S = build_S(muA)
scale = 1 / min(lens) ** 2
Sf = np.array([[float(x * scale) for x in row] for row in S])
wv_, V_ = np.linalg.eigh(Sf); lam = wv_[0]
print(f"lambda_min(scale*S) = {lam:.3e}")
if lam > 1e-7:
    tau = lam / 4; d = np.zeros(NA)
else:
    delta = max(1e-9, 1e-7 * float(np.max(np.abs(wv_))))
    d = np.zeros(NA)
    for k in range(NA):
        if wv_[k] < delta:
            need = 2.0 * (delta - wv_[k]); vk = np.abs(V_[:, k]); d += need * vk * vk.sum()
    d += delta * 1e-3
    tau = delta / 4
GD = 2 ** 64
dq = [F(math.ceil(x * GD), GD) for x in d]
muA = [muA[i] + dq[i] / scale for i in range(NA)]
S = build_S(muA)
Ssc = [[x * scale for x in row] for row in S]
Lf = np.linalg.cholesky(np.array([[float(x) for x in row] for row in Ssc]) - tau * np.eye(NA))
SH = 2 ** 40
Li = [[int(round(x * SH)) if k <= i else 0 for k, x in enumerate(row)] for i, row in enumerate(Lf)]
LL = [[F(sum(Li[i][k] * Li[j][k] for k in range(NA)), SH * SH) for j in range(NA)] for i in range(NA)]
R = [[Ssc[i][j] - LL[i][j] for j in range(NA)] for i in range(NA)]
dd_ok = all(sum((abs(R[i][j]) + abs(R[j][i])) / 2 for j in range(NA)) <= R[i][i] + abs(R[i][i]) for i in range(NA))
D_ = 8 * a**3 + 4 * a**2 - 2 * a + 1; TGT = F(4, a**3 * D_)
val = T + C - sum(muA) - zeta * BOUND - sum(t[6] for t in tris)
print(f"DD {dd_ok}; T={T}; bound - F* = {float(val - TGT):+.6e}; NA={NA}, tris={len(tris)}")
assert dd_ok and val >= TGT
assert all(x >= 0 for x in muA) and zeta >= 0
assert all((s1, s2, s3) in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)) for (_, _, _, s1, s2, s3, _) in tris)
assert all(p < q < r for (p, q, r, *_ ) in tris)
json.dump(dict(a=a, act=act, NA=NA, Q=[[str(x) for x in row] for row in QA], C=str(C), T=str(T),
               mu=[str(x) for x in muA], w=[str(x) for x in wA], zeta=str(zeta), B=str(BOUND), scale=str(scale),
               L=Li, tris=[(p, q, r, s1, s2, s3, str(v)) for (p, q, r, s1, s2, s3, v) in tris]),
          open(out, "w"))
print("wrote", out)
