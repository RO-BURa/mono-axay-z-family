# v2: rho > eps^2/3 case moved to fix/localize_exact_v2.py.
# 8.22 check: y < eps^2 case, exact rationals, a = 4..127
from fractions import Fraction as Fr
bad=[]
for a in range(5,128):
    e=Fr(1,a); D=8*a**3+4*a**2-2*a+1; Fs=Fr(4,a**3*D)
    c1=1-Fr(2,a)-Fr(1,a*a)-Fr(4,2*a-1); c2=1-Fr(8,2*a-1)
    # worst rho in [0, eps^2/3]: linear in rho, check both ends, minus eps^4
    m=min(c1*e**2, c1*e**2+c2*e**2/3)-e**4
    if not(m>0): bad.append(a)
    if a in (5,6,10,63,127): print(a, 'margin/eps^2 =', float(m/e**2))
print("fail:",bad)
