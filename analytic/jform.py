"""Coupling eliminated: for a FIXED x-range profile r (free in [0,1]) the best admissible multiples' colouring is
pointwise, giving
  J(r) = int_0^1 min(RR(w),BB(w)) dw + int_0^{1/a} |phi(w)| pi(w) dw,   phi = w - 2R(w),
  pi(w) = (1 - a r(aw))_+  if phi(w) > 0,   (a r(aw) - a + 1)_+  if phi(w) < 0,
and  min over couplings  M(r, rho) = J(r).  So  min M = min_r J(r)  (r free).  Checked here on a fine grid:
 (i) J(g*) = 1/(aD);  (ii) M(r,rho) >= J(r) for random coupled colourings;  (iii) threshold colourings:
     J = (b/a)^2/2 + (1/a - 2b)^2/2,  minimised at b = 2a/(4a^2+1) with value 1/(2a^2(4a^2+1))."""
import numpy as np
def J_of_r(a, r, K):
    """r: values on K equal cells of [0,1] (float)"""
    h = 1.0 / K
    # RR(w) at w = k h (k = 0..K): sum over cells, exact for piecewise-constant r is a piecewise-quadratic; use fine grid
    RRc = np.convolve(r, r) * h; BBc = np.convolve(1 - r, 1 - r) * h      # value of int_0^w at w=(k+1)h approx (midpoint rule)
    # integrate min(RR,BB) over w in [0,1] with the trapezoid on the convolution grid (approximation, K large)
    w = (np.arange(len(RRc)) + 1) * h
    sel = w <= 1 + 1e-12
    free = np.trapezoid(np.minimum(RRc[sel], BBc[sel]), w[sel])
    R = np.concatenate([[0], np.cumsum(r) * h]); wg = np.arange(K + 1) * h
    phi = wg - 2 * R
    pen = 0.0
    ws = np.linspace(0, 1 / a, 4001); ph = np.interp(ws, wg, phi)
    rv = r[np.minimum((a * ws * K).astype(int), K - 1)]
    pi = np.where(ph > 0, np.maximum(0, 1 - a * rv), np.maximum(0, a * rv - a + 1))
    pen = np.trapezoid(np.abs(ph) * pi, ws)
    return free + pen, free, pen
if __name__ == "__main__":
    import sys
    from fractions import Fraction as Fr
    from gstar import gstar, mono, coupled_r, pieces
    K = 6000
    for a in (2, 3, 4):
        D, r, rho, q = gstar(a)
        xm = (np.arange(K) + 0.5) / K
        rv = np.array([float(next(v for (p0, p1, v) in pieces(r) if p0 <= x < p1)) for x in xm])
        Jv, fr, pe = J_of_r(a, rv, K)
        print(f"a={a}: J(g*) = {Jv:.8f} (free {fr:.3e} + penalty {pe:.3e})   1/(aD) = {1/(a*D):.8f};  "
              f"predicted split {(2*a-1)**2/(a*D*D):.3e} + {(8*a*a+2)/D**2:.3e}")
        b = 2 * a / (4 * a * a + 1)
        rt = (xm < b).astype(float)
        print(f"      threshold b = 2a/(4a^2+1): J = {J_of_r(a, rt, K)[0]:.8f}   formula 1/(2a^2(4a^2+1)) = {1/(2*a*a*(4*a*a+1)):.8f}")
    # (ii) random coupled colourings: M >= J(r)
    rnd = np.random.default_rng(3)
    a = 2; worst = 1e9
    for t in range(20):
        k1, k2 = 6, 6
        bq = sorted(set([Fr(0), Fr(1)] + [Fr(int(x), 1000) for x in rnd.integers(1, 999, k1)]))
        qq = (bq, [Fr(int(v), 2) for v in rnd.integers(0, 3, len(bq) - 1)])
        br = sorted(set([Fr(0), Fr(1)] + [Fr(int(x), 1000) for x in rnd.integers(1, 999, k2)]))
        rr = (br, [Fr(int(v)) for v in rnd.integers(0, 2, len(br) - 1)])
        rc = coupled_r(a, rr, qq)
        M = float(mono(rc, rr))
        xm = (np.arange(K) + 0.5) / K
        rv = np.array([float(next(v for (p0, p1, v) in pieces(rc) if p0 <= x < p1)) for x in xm])
        Jv = J_of_r(a, rv, K)[0]
        worst = min(worst, M - Jv)
    print(f"random coupled colourings (a=2): min over 20 of M - J(r) = {worst:+.2e}  (>= -discretisation error)")
