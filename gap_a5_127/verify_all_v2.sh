#!/bin/sh
# v2: runs every exact / symbolic check used by proof_a5_127_v2.md and stops on any failure. Author: AI Assistant.
cd "$(dirname "$0")" || exit 1
run() { echo "== $1"; out=$(python3 "$2" 2>&1); st=$?; echo "$out" | tail -12
  if [ $st -ne 0 ]; then echo "ERROR in $2"; exit 1; fi
  if echo "$out" | grep -q "^fail:" && ! echo "$out" | grep -q "^fail: \[\]"; then echo "FAILURE in $2"; exit 1; fi; }
run "far case (sec 5)" fix/far_exact.py
run "case 4b first-order margin (sec 7)" limit/localize_small_y_v2.py
run "cases 2, 3, 4a (sec 6-8)" fix/localize_exact_v2.py
run "case 3 inner minimum (sec 10.1)" inner/jy_sym.py
run "case 4b region R1 (sec 10.2)" inner/j_sym.py
run "case 4b region R2 (sec 10.2)" inner/r2bound.py
run "J(g*) = F* exactly (sec 10.2)" inner/j3exact.py
echo "ALL CHECKS PASSED"
