"""Constrained version of hjb.py: min L over P with a zero in [1/2, 1] (i.e. v = P(1-s) hits 0 for
some s in [0,1/2]), the 'late last zero' case.  Integer DP in units h^2, h = 1/(2N).  usage: N"""
import sys
N = int(sys.argv[1]); INF = 10**9; R = range(-N, N+1)
Wf = {(m, n): (0 if m == n else INF) for m in R for n in R}           # requirement already met
Wn = {(m, n): (0 if (m == n and n == 0) else INF) for m in R for n in R}  # still need v=0 (at s=1/2 here)
for k in range(N-1, -1, -1):
    NF, NN = {}, {}
    for m in R:
        for n in R:
            bf = bn = INF
            for du in (-1, 1):
                for dv in (-1, 1):
                    m2, n2 = m+du, n+dv
                    if abs(m2) > N or abs(n2) > N: continue
                    c = 2*N - (abs(m)+abs(m2)) - (abs(n)+abs(n2)) + du*((n-m)+(n2-m2))
                    bf = min(bf, c + Wf[(m2, n2)])
                    bn = min(bn, c + (Wf[(m2, n2)] if n2 == 0 else Wn[(m2, n2)]))
            NF[(m, n)] = bf; NN[(m, n)] = bn if n != 0 else bf
    Wf, Wn = NF, NN
h2 = 1.0/(2*N)**2
best = min((Wn[(0, n)], n) for n in R if n != 0)
print(f"N={N}: min L with a zero of P in [1/2,1) = {best[0]*h2:.6f} (at P(1) = {best[1]/(2*N):+.3f})")
print("  by P(1):", [(n/(2*N), round(Wn[(0, n)]*h2, 5)) for n in R if n % max(1, N//5) == 0 and n != 0])
