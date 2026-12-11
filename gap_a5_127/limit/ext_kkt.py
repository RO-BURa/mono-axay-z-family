"""KKT + Hessian of exact F on the extended class at g*, variables (z0,z1,p,q,r), z>=0.
F is piecewise quadratic; FD with step h inside the regime z0,z1 in (0, p/a).  usage: a..."""
import sys
avals = [int(x) for x in sys.argv[1:]]
src = open('/mnt/project-files/axay-gap/landscape/stationary_search.py').read().split("rng = np.random")[0]
for A_ in avals:
    sys.argv = ['x', str(A_), '0']; exec(src)
    p = 4*a/D; q = (8*a*a+4*a-2)/D; r = (4*a+2)/D
    def F(v):
        z0, z1, pp, qq, rr = v
        return Fval(Col(sorted([z1, rr]), 1.0, sorted([z0, pp, qq]), 1.0))
    for (c0, c1) in [(2, 5), (5, 2)]:
     h = 1e-3*p/a; x0 = np.array([c0*h, c1*h, p, q, r]); n = 5; zz = x0[:2].copy(); h = h/4
     f0 = F(x0); H = np.zeros((n, n)); g = np.zeros(n)
     E = np.eye(n)*h
     for i in range(n):
         g[i] = (F(x0+E[i]) - F(x0-E[i]))/(2*h)
         for j in range(n):
             H[i, j] = (F(x0+E[i]+E[j]) - F(x0+E[i]-E[j]) - F(x0-E[i]+E[j]) + F(x0-E[i]-E[j]))/(4*h*h)
     H = (H+H.T)/2
     # gradient at z=0 (one-sided, extrapolate): g_z(0) = g_z(h) - H[z,:]·(h,h,0,0,0)
     gz0 = g[:2] - H[:2, :2] @ zz
     ev = np.linalg.eigvalsh(H)
     # reduced: minimise over (p,q,r) for fixed z -> Schur complement
     S = H[:2, :2] - H[:2, 2:] @ np.linalg.solve(H[2:, 2:], H[2:, :2])
     print(f"a={a} order{(c0,c1)}: grad_z(0)/F*={gz0/Fstar}, grad_pqr/F*={np.round(g[2:]/Fstar,4)}, eig(H) min={ev.min():.4e} max={ev.max():.4e}, Schur eig={np.linalg.eigvalsh(S)}")
