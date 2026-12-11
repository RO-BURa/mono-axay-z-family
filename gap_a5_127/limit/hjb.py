# Backward DP for L = int_0^{1/2} [1 - 2|u| - 2|v| + 2u'(v-u)] ds,
# u(0)=0, v(0) free, u(1/2)=v(1/2), |u'|,|v'|<=1, lattice step h=1/(2N). Exact rational (units h^2).
import sys
from fractions import Fraction
N=int(sys.argv[1]); h=Fraction(1,2*N)
# integral of |x| over a step from m*h to m'*h (|m-m'|<=1), length h: h*h*(|m|+|m'|)/2
INF=10**9
R=range(-N,N+1)
W={ (m,n):(0 if m==n else INF) for m in R for n in R}
hist=[W]
for k in range(N-1,-1,-1):
    s0=k  # s=k*h
    NW={}
    for m in R:
        for n in R:
            best=INF
            for du in (-1,1):
                for dv in (-1,1):
                    m2,n2=m+du,n+dv
                    if (m2,n2) not in W or W[(m2,n2)]>=INF: continue
                    # cost in units h^2: 1*h -> 2N*... use units h^2: h = h^2/h -> 2N units
                    c = 2*N  # int 1 ds over step = h = 2N h^2
                    c -= (abs(m)+abs(m2)) + (abs(n)+abs(n2))  # 2*int|u| = h^2(|m|+|m2|)
                    # 2u'(v-u) over step: u'=du, v-u linear from (n-m) to (n2-m2): 2*du*h*h*avg
                    c += du*((n-m)+(n2-m2))
                    best=min(best,c+W[(m2,n2)])
            NW[(m,n)]=best
    W=NW; hist.append(W)
hist=hist[::-1]  # hist[k] = W at s=k h
vals=[hist[0][(0,n)] for n in R]
print("min W(0,0,v) [units h^2] =",min(vals))
print("W(0,0,v)*h^2:", [float(x*h*h) for x in vals][::max(1,N//10)])
import pickle; pickle.dump((N,hist),open(f"/tmp/hjb_{N}.pkl","wb"))
