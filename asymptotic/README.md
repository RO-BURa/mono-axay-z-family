**English** | [한국어](README.ko.md)

# ax + ay = z — the asymptotic theorem as a → ∞ (proof complete)

## Result

M_a(n) is the minimum, over all 2-colourings of {1, …, n}, of the number of monochromatic ordered solutions of ax + ay = z.

    lim_{a→∞} 8a⁶ · liminf_n M_a(n)/n² = lim_{a→∞} 8a⁶ · limsup_n M_a(n)/n² = 1.

**Explicit form.** For every integer a ≥ 65536 and every n,

    (1 − 800/a) · n²/(8a⁶) − 4n  ≤  M_a(n)  ≤  n²/(8a⁶),

so 1 − 800/a − 32a⁶/n ≤ 8a⁶·M_a(n)/n² ≤ 1. **The whole inequality is machine-checked in Lean 4** (separate repository `mono-axay-z-asymptotic-lean4`, no sorry, standard axioms only).

**Meaning.**
- The conjectured formula n²/(a³D(a)), D = 8a³ + 4a² − 2a + 1, is **correct to leading order** as a → ∞.
- Previously known were the upper bound n²/(2a⁴) (De Loera et al., not tight) and Ω(n²) without a constant (Costello–Elvin). The asymptotic theorem shows that the true order is a⁻⁶ and the constant is 1/8.

**Third-order term (Theorem G3, new; [`SECOND_ORDER.md`](SECOND_ORDER.md) §7, in Korean; the English version is Section 11 of the paper).** For every integer a ≥ 32768 and every n,

    M_a(n)  ≥  (1 − 1/(2a) + 1/(2a²) − 2/a³) · n²/(8a⁶) − 4n,

and in the continuum model 1 − 1/(2a) + 1/(2a²) − 2/a³ ≤ 8a²Ĵ_min ≤ 4a²/(4a² + 2a − 1), so a²(8a²Ĵ_min − 1 + 1/(2a)) → 1/2. The conjectured formula 8a³/D = 1 − 1/(2a) + 1/(2a²) − … is therefore correct up to its third term. The new ingredient: at a balanced point c the red mass above c equals the blue mass below c, so the blue multiples needed for the second-order term force the same amount of red above c, whose linear cost is the third-order term. The upper bound comes from a simple colouring (multiples red on [0, A), non-multiples red on [0, B), A = 2a²/(4a² + 2a − 1), B = (2a² + a)/(4a² + 2a − 1)). Verified in Lean (`Asym.J_third_order`, `Jmin_third_bounds`, `Jmin_third_order`, `Mmin_lower_third`) and checked in exact rational arithmetic (`third_check.py`).

**Second-order term for all colourings (Theorem G; [`SECOND_ORDER.md`](SECOND_ORDER.md) §6, in Korean; the English version is Section 10 of the paper).** For every integer a ≥ 32768 and every n,

    M_a(n)  ≥  (1 − 1/(2a) − 1/a³) · n²/(8a⁶) − 4n,

and in the continuum model 1 − 1/(2a) − 1/a³ ≤ 8a²Ĵ_min ≤ 1 − 1/(2a+5), so a(1 − 8a²Ĵ_min) → 1/2. So the conjectured formula is correct up to its second-order term −1/(2a) for all colourings; the remaining gap to the conjectured value 8a³/D = 1 − 1/(2a) + 1/(2a²) − … is of order 1/a². The key is to measure the threshold at a *balanced point* c, where the red mass of [0, 2c] is exactly c. There every defect costs exactly its linear charge, so no ladder and no reduction to threshold colourings is needed. Verified in Lean (`Asym.J_second_order`, `Jmin_second_bounds`, `Jmin_second_order`, `Mmin_lower_second`) and checked in exact rational arithmetic (`balanced_check.py`).

**Second-order term in the threshold class (earlier result; Section 9 of the paper).** Restricted to colourings in which the non-multiples are coloured by a single threshold (multiples and large sums free), for a ≥ 8192 the continuum value satisfies

    1 − 1/(2a) − 1.001/a²  ≤  8a²Ĵ   (minimum over the class ≤ 8a³/D < 1 − 1/(2a) + 1/(2a²)).

So within this class the conjectured formula is correct up to the second-order term −1/(2a). The lower bound, the matching upper bound 1 − 1/(2a+5) and the limit a(1 − 8a²J_min,thr) → 1/2 are all verified in Lean (`threshold_second_order`, `JminThr_bounds`, `JminThr_second_order`). The upper bound for all colourings also improves to 8a²J_min ≤ 1 − 1/(2a+5) (`Jmin_upper_second`). Theorem G above extends the lower bound to all colourings.

**Documents.** The full proof is in [`PROOF_ASYMPTOTIC.md`](PROOF_ASYMPTOTIC.md) (in Korean); its English version is the paper in [`../paper/`](../paper/). The skeleton of the proof:
- Discrete → continuum reduction (Lemma 0): the cubic cancellation [u=v=w] = (1−u)(1−v) + w(u+v−1) and block densities, error 3n
- Two-colour cancellation identity RR − BB = 2Q − ω
- Stability (Lemma S): elementary, via the half-square restriction and the excursion lemma, η = ε²/16
- Threshold charging (Lemma C)
- Excluding intermediate thresholds by the half-red test (Lemma H)
- Excluding "wide red" (Lemma R)
- The ladder (Lemma K)
- The main proof, in three cases
- The second-order term (Theorem G): the balanced identity, stability once at scale a, the far-red lemma
- The third-order term (Theorem G3): the red mass forced above the balanced point, and a two-threshold colouring for the upper bound

## Rigour

| Part | Status |
|---|---|
| Lemmas 0, S, C, H, R, K, identities, main proof | Elementary. Constants written out (a₀(τ) = max(65536, 800/τ), discrete error 4n); each step checked numerically |
| Proposition T (second-order term, threshold class) | Elementary. Verified in Lean (lower bound `Asym.threshold_second_order`; matching upper bound 1 − 1/(2a+5) and the limit `JminThr_bounds`, `JminThr_second_order`). Only J(g*) = a/D is a symbolic computation (not formalised) |
| Theorem G3 (third-order term) | Elementary, constants written out. Verified in Lean (`Asym.J_third_order`, upper bound `Asym.J_two_opt`, discrete form `Asym.Mmin_lower_third`); checked in exact rational arithmetic |
| Theorem G (second-order term, all colourings) | Elementary, constants written out. Verified in Lean (`Asym.J_second_order`, discrete form `Asym.Mmin_lower_second`); each step also checked in exact rational arithmetic |
| Lean 4 | Fully machine-checked (`mono-axay-z-asymptotic-lean4`, no sorry). The final statements are the discrete inequalities above (`Asym.Mmin_bounds`, `Asym.Mmin_lower_second`, `Asym.Mmin_lower_third`) |

**Limitations.**
- Exact values for individual a are proved separately only for a = 2, 3, 4 (main part of the repository); a ≥ 5 remains open.
- The constants 65536, 800 and 4, and 32768 in Theorems G and G3, are not optimal. No independent expert review yet.

## Files

| File | Content |
|---|---|
| `PROOF_ASYMPTOTIC.md` | Full proof of the asymptotic theorem, rigour table, Lean blueprint (Korean) |
| `asymptotic_checks.py` | Checks the identities, the chain of Lemma H, Lemma R and the closed form of Lemma C on grids |
| `log_asymptotic_checks.txt` | Output for seeds 1, 7, 11, 23 |
| `lemmaC_check.py` | The intermediate form of Lemma C without structural assumptions (a = 6, 10) |
| `lemmaS_elementary_check.py` | Each step of the elementary proof of Lemma S (400 colourings) |
| `log_lemmaS_elementary_check.txt` | Its output |
| `charging.py`, `ratio.py` | The charging inequality (★) of an earlier stage and its ratio at g* |
| `stability_test.py` | Weighted stability test of an earlier stage; the asymptotic theorem uses only the weaker stability (Lemma S) |
| `SECOND_ORDER.md` | Second-order term: its origin (exact computation), Proposition T (threshold class), loss decomposition of the earlier proof, Theorem G for all colourings (§6) and Theorem G3, the third-order term (§7) (Korean) |
| `second_order.py`, `log_second_order.txt` | Exact computation of the effect of each boundary and of the one-parameter family; loss decomposition |
| `threshold_class_check.py`, `log_threshold_class_check.txt` | Checks the inequalities of Proposition T (exact rationals, 10698 threshold colourings) |
| `fuzzy_check.py`, `log_fuzzy_check.txt` | Blurred-boundary experiment (all worse than g*) |
| `balanced_check.py`, `log_balanced_check.txt` | Theorem G: the identities (B1), (B3), each inequality of the proof chain and the final bound (exact rationals) |
| `third_check.py`, `log_third_check.txt` | Theorem G3: the value of the two-threshold colouring, the inequalities (R), (P), Proposition G″ and the final bound (exact rationals) |

## Running (Python 3 + numpy)

    python3 asymptotic_checks.py 1      # about 1 s
    python3 lemmaC_check.py 6         # several minutes
    python3 lemmaS_elementary_check.py   # about 1 s
    python3 charging.py 4
    python3 second_order.py              # a few seconds
    python3 threshold_class_check.py 1 2 3 4 5 6 7 8 9 10   # about 30 s
    python3 fuzzy_check.py               # 1 s
    python3 balanced_check.py all        # a few minutes
    python3 third_check.py all           # about 2 minutes

## Records of earlier stages

- **Charging inequality (★).** It holds for every colouring:

      Ĵ ≥ (1/a)∫₀^{1/2}[μRR(ζ/a) + 2(1−μ)K] + 2(1−1/a)∫₀^{1/2}(1−q)K.

  It gives 1/(4a(2a+1)) for the ideal structure and is the prototype of Lemma C.
- **Block induction "Lemma F" (far blue dominance).** Replaced by Lemma H, which uses the half-red test; it is shorter and its constants do not depend on a.
- **Compactness proof of Lemma S.** It used weak-* compactness, density points and the Macbeath–Kneser inequality on the circle, and gave no explicit η(ε). Replaced by the elementary proof (η = ε²/16).
