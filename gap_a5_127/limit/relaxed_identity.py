"""Check the penalty form of F for RELAXED colourings (|g0|,|g1| <= 1 on [0,eps], tail g0 = -sign P(x/a)):
F = 1/(2a^2) + A(G,G) + 2B(G,g0)  vs  Pen1 + Pen2 + P3 with P3 = 2 int_0^{eps^2} |P(t)| (1 + g0(at) sigma(t)) dt.
Grid midpoint rule, N cells on [0,eps].  usage: a N trials"""
import sys, numpy as np
a, N, TR = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
eps = 1/a; lam = (a-1)/a; h = eps/N; x = (np.arange(N)+0.5)*h
rng = np.random.default_rng(0)
for tr in range(TR):
    # piecewise-constant relaxed values on 12 blocks
    def rand_fn():
        v = rng.uniform(-1, 1, 12); v[rng.random(12) < 0.5] = np.sign(v[rng.random(12) < 0.5].sum() or 1)
        return v[np.minimum((x/eps*12).astype(int), 11)]
    g0h, g1 = rand_fn(), rand_fn()
    G = g0h/a + lam*g1
    P = np.concatenate([[0], np.cumsum(G)*h])              # P at grid nodes k*h
    Pf = lambda t: np.interp(t, np.arange(N+1)*h, P)
    # g0 on [0,1]: head on [0,eps], tail -sign P(y/a)
    M = 40*N; yy = eps + (np.arange(M)+0.5)*(1-eps)/M; dy = (1-eps)/M
    tail = -np.sign(Pf(yy/a)); tail[tail == 0] = -1
    # A = int int_{s+t<=eps} G G = int G(s) P(eps-s) ds
    A = np.sum(G*Pf(eps - x))*h
    # B = (1/a) int_0^eps G(t) int_{at}^1 g0
    I_tail_from = lambda y: np.sum(tail[yy >= y])*dy
    head_cum = np.concatenate([[0], np.cumsum(g0h)*h]); I_head = head_cum[-1]
    def int_from(y):  # int_y^1 g0, y = a t in [0, 1]
        if y <= eps: return I_head - np.interp(y, np.arange(N+1)*h, head_cum) + np.sum(tail)*dy
        return I_tail_from(y)
    B = sum(G[i]*int_from(a*x[i]) for i in range(N))*h/a
    F = 1/(2*a*a) + A + 2*B
    # penalty form
    s = x[x <= eps/2]; Gs = G[:len(s)]; Ps = Pf(s); sg = np.sign(Ps); Pm = Pf(eps - s); Gm = np.interp(eps - s, x, G)
    dP = Pm - Ps
    pen1 = np.sum(2*(eps - 2*s - np.abs(dP))*(1 - Gs*sg))*h
    mm = np.minimum(np.abs(Ps), np.maximum(np.abs(Ps) - sg*Pm, 0))
    pen2 = np.sum(4*mm*(1 + Gm*sg))*h
    t = (np.arange(N)+0.5)*(eps*eps/N); g0at = np.interp(a*t, x, g0h)
    p3 = np.sum(2*np.abs(Pf(t))*(1 + g0at*np.sign(Pf(t))))*(eps*eps/N)
    print(f"trial {tr}: F={F:.6e}  pen sum={pen1+pen2+p3:.6e}  rel diff={(pen1+pen2+p3-F)/F:+.2e}")
