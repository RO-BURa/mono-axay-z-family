# y >= eps^2 case, drop coupling: J_y = y^2 - 4 int_0^y P_- + (2/a) int s (G0-G)_+ ; 3-piece monotone, P(y)=0
from fractions import Fraction as Fr
import sys
def run(A,c):
    a=Fr(A); e=1/a; D=8*a**3+4*a**2-2*a+1; Fs=Fr(4)/(a**3*D); G0=-(1-2/a)
    y=c*e*e; best=None
    # P(y)=0: -x1 + G0(x2-x1) + (y-x2) = 0 -> x2 = (y - x1 - G0 x1)/(1-G0)... solve
    N=400
    for i in range(N+1):
        x1=e**3+(y-e**3)*Fr(i,N)
        x2=(y-x1*(1+G0))/(1-G0)
        if not (x1<=x2<=y): continue
        # P negative on whole [0,y) since convex with P(0)=P(y)=0
        # int P_- = -int P ; int P = area
        P1=-x1; P2=P1+G0*(x2-x1)
        intP=-x1*x1/2+(P1+P2)/2*(x2-x1)+(P2+0)/2*(y-x2)
        T2=(2/a)*((1+G0)*x1*x1/2)
        v=y*y+4*intP+T2
        if best is None or v<best[0]: best=(v,x1,x2)
    return float(best[0]/Fs), float(best[1]/e**2), float(best[2]/e**2)
for A in [5,10,63]:
    print(A,[ (c,run(A,Fr(c))) for c in ["1","1.01","1.05"]])
