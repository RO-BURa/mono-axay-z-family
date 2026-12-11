# 8.20 far case: exact check of 4[(T-e)^2/2 - T(e/2 + e/a)] > eps^6/2 > F*, T = 0.2 eps^2, e = 2.5 eps^5, a = 5..127
from fractions import Fraction as Fr
bad=[]
for a in range(5,128):
    A=Fr(a); E=1/A; D=8*A**3+4*A**2-2*A+1; Fs=Fr(4)/(A**3*D); eta=E**6/2
    T=Fr(1,5)*E**2; e=Fr(5,2)*E**5
    lb=4*((T-e)**2/2-T*(e/2+e/A))
    if not (lb>eta>Fs and Fr(1,10)*E>=e): bad.append(a)
    if a==5: print("a=5: P3 lower bound / F* =",float(lb/Fs))
print("fail:",bad)
