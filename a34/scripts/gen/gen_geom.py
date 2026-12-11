"""Exact geometry for the general tool (regions = intersections of half-planes p s + q t <= k)."""
from fractions import Fraction as F
from cont import rect_area
from gamma import gamma_const

def fibre_len(hp, s, y0, y1):
    """length of {t in [y0,y1] : p s + q t <= k for all (p,q,k) in hp} (exact)."""
    lo, hi = y0, y1
    for (p, q, k) in hp:
        if q > 0:
            hi = min(hi, (k - p * s) / q)
        elif q < 0:
            lo = max(lo, (k - p * s) / q)
        else:
            if p * s > k:
                return F(0)
    return max(F(0), hi - lo)

def fibre_nodes(hp, x0, x1, y0, y1):
    pts = {x0, x1}
    for (p, q, k) in hp:
        if p != 0:
            for o in (y0, y1):
                v = (k - q * o) / p
                if x0 < v < x1:
                    pts.add(v)
    for i in range(len(hp)):
        for j in range(i + 1, len(hp)):
            (p1, q1, k1), (p2, q2, k2) = hp[i], hp[j]
            det = p1 * q2 - p2 * q1
            if det != 0:
                s = (k1 * q2 - k2 * q1) / det
                if x0 < s < x1:
                    pts.add(s)
    return sorted(pts)

def swap(hp):
    return [(q, p, k) for (p, q, k) in hp]

def cut_data(hp, x0, x1, y0, y1):
    """area, full, kbar, W, gamma_c (x-side fibre over d), gamma_d (y-side fibre over c)."""
    full = (x1 - x0) * (y1 - y0)
    ar = rect_area(x0, x1, y0, y1, hp)
    kb = ar / full
    W = max(kb, 1 - kb)
    xs = fibre_nodes(hp, x0, x1, y0, y1)
    gc = gamma_const([(x - x0) / (x1 - x0) for x in xs], [fibre_len(hp, x, y0, y1) for x in xs])
    hs = swap(hp)
    ys = fibre_nodes(hs, y0, y1, x0, x1)
    gd = gamma_const([(y - y0) / (y1 - y0) for y in ys], [fibre_len(hs, y, x0, x1) for y in ys])
    return dict(ar=ar, full=full, kb=kb, W=W, gc=gc, gd=gd)

def make_grid(spec):
    """'u:m'  or  'bp:m:b1,b2,..:w:sb'  (fractions as strings like 8/77)."""
    parts = spec.split(":")
    if parts[0] == "u":
        m = int(parts[1]); return [F(i, m) for i in range(m + 1)]
    if parts[0] == "nu2":
        # fine step 1/(aM) on [0,1/a]; independent coarse step 1/Z on [1/a,1] (only z-positions live there)
        M, a_, Z = int(parts[1]), int(parts[2]), int(parts[3])
        bps = [F(x) for x in parts[4].split(",")] if len(parts) > 4 and parts[4] else []
        S = set(F(i, a_ * M) for i in range(M + 1)) | set(F(k, Z) for k in range(Z + 1) if F(k, Z) >= F(1, a_)) | set(bps)
        S |= {F(0), F(1)}
        return sorted(S)
    if parts[0] == "nu":
        # non-uniform grid for a x + a y = z: step 1/(aM) on [0,1/a] (where x,y live), step 1/M on [0,1];
        # the map s -> a s sends the fine points onto the coarse ones, so B-kernel cuts are diagonal.
        M, a_ = int(parts[1]), int(parts[2])
        bps = [F(x) for x in parts[3].split(",")] if len(parts) > 3 and parts[3] else []
        S = set(F(i, a_ * M) for i in range(M + 1)) | set(F(k, M) for k in range(M + 1)) | set(bps)
        return sorted(S)
    m = int(parts[1]); bps = [F(x) for x in parts[2].split(",")] if parts[2] else []
    w, sb = F(parts[3]), F(parts[4])
    S = set(F(i, m) for i in range(m + 1)) | set(bps)
    for bpt in bps:
        j = 1
        while j * sb <= w:
            for v in (bpt - j * sb, bpt + j * sb):
                if 0 < v < 1:
                    S.add(v)
            j += 1
    return sorted(S)
