"""Generate the per-a cell-inequality Lean files from templates (AI Assistant)."""
import sys, os
from fractions import Fraction as F
a = int(sys.argv[1]); files = sys.argv[2:]
P = {3: dict(M=43, IA=27, NA=70, P1="12/247", P2="82/247", Q="14/247"),
     4: dict(M=59, IA=35, NA=94, P1="16/569", P2="142/569", Q="18/569")}[a]
M = P["M"]
tok = {"@A@": str(a), "@W@": str(a - 1), "@AA@": str(a * a), "@TT@": str(2 * a * a),
       "@NS@": "A%d" % a, "@F@": "F%d" % a, "@M@": str(M), "@M1@": str(M + 1), "@M2@": str(2 * M),
       "@IA@": str(P["IA"]), "@NA@": str(P["NA"]), "@REST@": str(M - P["IA"]),
       "@MIA@": str(M + P["IA"]),
       "@P1@": P["P1"], "@P2@": P["P2"], "@Q@": P["Q"], "@OMS@": "%d/%d" % (a + 1, a)}
tok["@ROWS@"] = "\n".join("theorem rowOK_%d : rowOK %d = true := by decide +kernel" % (k, k) for k in range(2 * M))
tok["@CASES@"] = "\n".join("  · exact rowOK_%d" % k for k in range(2 * M))
import os
_H = os.path.dirname(os.path.abspath(__file__))
T = os.path.join(_H, "tmpl") + "/"; O = os.path.join(_H, "..", "lean", "Axay34") + "/"
for f in files:
    s = open(T + f + ".t").read()
    for k in sorted(tok, key=len, reverse=True):
        s = s.replace(k, tok[k])
    assert "@" not in s.replace("@[", ""), (f, [l for l in s.splitlines() if "@" in l][:3])
    open(O + f + str(a) + ".lean", "w").write(s)
    print("wrote", f + str(a))
