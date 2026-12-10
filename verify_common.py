"""PSD proof helpers: float Cholesky with Higham bound, and exact residual + Gershgorin."""
import math
from fractions import Fraction as F
import numpy as np

# ------------------------------------------------------------------ PSD proofs
U = 2.0 ** -53


def chol_float_proof(Mex, tau):
    n = Mex.shape[0]
    Mf = np.array([[float(v) for v in r] for r in Mex])
    frob = math.sqrt(sum(float(v) ** 2 for v in Mex.flat)) * (1 + 1e-12)
    N = Mf.copy()
    for i in range(n):
        N[i, i] -= tau
    diag_round = U * float(np.max(np.abs(np.diag(N)))) * 1.0001
    L = np.zeros_like(N)
    for j in range(n):
        s = N[j, j] - np.dot(L[j, :j], L[j, :j])
        if not s > 0:
            return False, None
        L[j, j] = math.sqrt(s)
        if j + 1 < n:
            L[j + 1:, j] = (N[j + 1:, j] - L[j + 1:, :j] @ L[j, :j]) / L[j, j]
    gam = (n + 1) * U / (1 - (n + 1) * U)
    LF2 = float(np.sum(L * L)) * (1 + 1e-10)
    lower = tau - gam * LF2 - U * frob - diag_round     # Higham Thm 10.3 + Weyl
    return lower > 0, lower


def exact_proof(Mex, tau):
    n = Mex.shape[0]
    den = tau.denominator
    for v in Mex.flat:
        den = den * v.denominator // math.gcd(den, v.denominator)
    Mi = [[int(v * den) for v in row] for row in Mex]
    Mf = np.array([[float(v) for v in row] for row in Mex]) - float(tau) * np.eye(n)
    try:
        L = np.linalg.cholesky(Mf)
    except np.linalg.LinAlgError:
        return False, None
    SH = 2 ** 40
    Li = [[int(round(x * SH)) for x in row] for row in L]
    taui = int(tau * den)
    worst = 0
    for i in range(n):
        rs = 0
        for j in range(n):
            k = min(i, j) + 1
            s = sum(Li[i][t] * Li[j][t] for t in range(k))
            rs += abs((Mi[i][j] - (taui if i == j else 0)) * SH * SH - den * s)
        worst = max(worst, rs)
    return taui * SH * SH > worst, F(worst, den * SH * SH)


