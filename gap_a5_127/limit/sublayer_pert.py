"""Small perturbations of g* inside the sub-layer [0,p/a]: flip g0 and/or g1 to + on an interval
[x, x+d].  Report (F-F*)/F* and its ratio to d, d^2.  usage: a"""
import sys
a_ = sys.argv[1]; sys.argv = ['x', a_, '0']
exec(open('/mnt/project-files/axay-gap/landscape/stationary_search.py').read().split("rng = np.random")[0])
p = 4*a/D; q = (8*a*a+4*a-2)/D; r = (4*a+2)/D; t0 = eps*eps*(1-(2*a+1)/D)
print(f"a={a} p/a={p/a:.3e} t0={t0:.3e} eps^2={eps*eps:.3e} p={p:.3e}")
def F_of(i0, i1):
    # i0, i1: lists of (x,y) intervals where g0 (resp g1) flipped to +
    b0 = [x for iv in i0 for x in iv] + [p, q]; b1 = [x for iv in i1 for x in iv] + [r]
    return Fval(Col(b1, -1.0, b0, -1.0))
base = F_of([], []); print("F(g*)/F* =", base/Fstar)
for frac in [0.0, 0.3, 0.7, 0.95]:
    x = frac*p/a
    for d in [p/a*0.02, p/a*0.005]:
        res = []
        for mode in ["g0", "g1", "both"]:
            i0 = [(x, x+d)] if mode in ("g0","both") else []; i1 = [(x, x+d)] if mode in ("g1","both") else []
            dF = (F_of(i0, i1) - base)
            res.append(f"{mode}: dF/d={dF/d:+.4e} dF/d^2={dF/d/d:+.4e}")
        print(f"x={frac:.2f}p/a d={d:.2e} | " + " | ".join(res))
# reference: slope just outside, x in [p/a, p]
for x in [1.2*p/a, 0.5*p]:
    d = p/a*0.005
    dF = F_of([(x, x+d)], []) - base; dF1 = F_of([], [(x, x+d)]) - base
    print(f"outside x={x/(p/a):.2f}p/a : g0 dF/d={dF/d:+.4e}  g1 dF/d={dF1/d:+.4e}")
