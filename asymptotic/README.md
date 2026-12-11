**English** | [한국어](README.ko.md)

# ax + ay = z — the asymptotic theorem as a → ∞, and the exact value for a ≥ 64

## Result

M_a(n) is the minimum, over all 2-colourings of {1, …, n}, of the number of monochromatic ordered solutions of ax + ay = z.

    lim_{a→∞} 8a⁶ · liminf_n M_a(n)/n² = lim_{a→∞} 8a⁶ · limsup_n M_a(n)/n² = 1.

**Explicit form.** For every integer a ≥ 65536 and every n,

    (1 − 800/a) · n²/(8a⁶) − 4n  ≤  M_a(n)  ≤  n²/(8a⁶),

so 1 − 800/a − 32a⁶/n ≤ 8a⁶·M_a(n)/n² ≤ 1. **The whole inequality is machine-checked in Lean 4** (separate repository `mono-axay-z-asymptotic-lean4`, no sorry, standard axioms only).

**Meaning.**
- The conjectured formula n²/(a³D(a)), D = 8a³ + 4a² − 2a + 1, is **correct to leading order** as a → ∞.
- Previously known were the upper bound n²/(2a⁴) (De Loera et al., not tight) and Ω(n²) without a constant (Costello–Elvin). The asymptotic theorem shows that the true order is a⁻⁶ and the constant is 1/8.

**Exact value for a ≥ 64 (Theorem G4; [`SECOND_ORDER.md`](SECOND_ORDER.md) §8, in Korean; the English version is Section 12 of the paper).** For every real a ≥ 64 the continuum minimum is exactly

    Ĵ_min(a) = a/D(a),      D(a) = 8a³ + 4a² − 2a + 1,

and for every integer a ≥ 64 and every n,

    n²/(a³D(a)) − 4n  ≤  M_a(n)  ≤  n²/(a³D(a)) + 7n,

where the upper bound holds for every integer a ≥ 2. So **the conjecture M_a(n) = n²/(a³D(a)) + O(n) holds for every integer a ≥ 64, and both bounds are verified in Lean** (`Asym.Mmin_exact_64`). The upper bound uses the discrete g*: for n = a²Dt its thresholds fall exactly on block ends, so its step densities are g* except on a countable set, and the discrete–continuum comparison in the other direction gives at most n²/(a³D) + 4n solutions (`Asym.Mmin_upper_exact`, `SECOND_ORDER.md` §8.6; it was first obtained by the symbolic computation of the main part of the repository). The proof sharpens three places of Theorem G3: the red above the balanced point consists of non-multiples, whose density is at most 1 − 1/a; the red multiples in [c, 2c] and [2c, 1] are paid separately by the red-sum term W₀; and the outer red pairs created by the red tail of g* are counted exactly by a triangle Fubini argument. The resulting lower bound c²/((a+1)(2a−1)) + a(1 − 2c)²/(2a+1) has minimum exactly a/D, attained at the balanced point of g*; the remaining cases have 8a²Ĵ ≥ 1. The colouring g* attains a/D. The first proof needed a ≥ 32768 (`Asym.J_exact`, `Asym.Jmin_exact`, `Asym.Mmin_lower_exact`); the threshold 32768 came only from generous constants in locating the threshold of the colouring. **New:** with a version of Lemma R whose windows have constant size (Lemma R₂), a weaker hypothesis in Lemma H (Lemma H₂), a shorter window in the far-red lemma (Lemma F₂), and a crude form of Proposition G″ for a large half-red deficit, the same proof works for a ≥ 128 (`SECOND_ORDER.md` §8.8). **Newer:** the core lemmas of Propositions G″ and (H) need only c > 0 and c ≥ 1/3 instead of c ≥ 2/5; Lemma H with the two error terms of Lemma S kept apart (Lemma H₃); the identity β(c) = red mass of [c, 2c] at a balanced point, which gives β(c) ≤ (c + 2)/a; and a crude form of Proposition G″ that keeps the absorption terms. With these the proof works for a ≥ 64 (`SECOND_ORDER.md` §8.9). Verified in Lean (`Asym.J_exact_64`, `Asym.Jmin_exact_64`, `Asym.Mmin_lower_exact_64`; the a ≥ 128 versions `Asym.J_exact_128` etc.; upper bounds `Asym.J_star_opt` and `Asym.Mmin_upper_exact`) and checked in exact arithmetic (`exact_check.py`, `threshold_check.py`, `discrete_upper_check.py`).

**Third-order term (Theorem G3; [`SECOND_ORDER.md`](SECOND_ORDER.md) §7, in Korean; the English version is Section 11 of the paper).** For every integer a ≥ 64 and every n (proved first for a ≥ 32768; for 64 ≤ a it follows from Theorem G4),

    M_a(n)  ≥  (1 − 1/(2a) + 1/(2a²) − 2/a³) · n²/(8a⁶) − 4n,

and in the continuum model 1 − 1/(2a) + 1/(2a²) − 2/a³ ≤ 8a²Ĵ_min ≤ 4a²/(4a² + 2a − 1), so a²(8a²Ĵ_min − 1 + 1/(2a)) → 1/2. The conjectured formula 8a³/D = 1 − 1/(2a) + 1/(2a²) − … is therefore correct up to its third term. The new ingredient: at a balanced point c the red mass above c equals the blue mass below c, so the blue multiples needed for the second-order term force the same amount of red above c, whose linear cost is the third-order term. The upper bound comes from a simple colouring (multiples red on [0, A), non-multiples red on [0, B), A = 2a²/(4a² + 2a − 1), B = (2a² + a)/(4a² + 2a − 1)). Verified in Lean (`Asym.J_third_order`, `Jmin_third_bounds`, `Jmin_third_order`, `Mmin_lower_third`; for a ≥ 64 `J_third_order_64`, `Mmin_lower_third_64`) and checked in exact rational arithmetic (`third_check.py`).

**Second-order term for all colourings (Theorem G; [`SECOND_ORDER.md`](SECOND_ORDER.md) §6, in Korean; the English version is Section 10 of the paper).** For every integer a ≥ 64 and every n (proved first for a ≥ 32768; for 64 ≤ a it follows from Theorem G4),

    M_a(n)  ≥  (1 − 1/(2a) − 1/a³) · n²/(8a⁶) − 4n,

and in the continuum model 1 − 1/(2a) − 1/a³ ≤ 8a²Ĵ_min ≤ 1 − 1/(2a+5), so a(1 − 8a²Ĵ_min) → 1/2. So the conjectured formula is correct up to its second-order term −1/(2a) for all colourings; the remaining gap to the conjectured value 8a³/D = 1 − 1/(2a) + 1/(2a²) − … is of order 1/a². The key is to measure the threshold at a *balanced point* c, where the red mass of [0, 2c] is exactly c. There every defect costs exactly its linear charge, so no ladder and no reduction to threshold colourings is needed. Verified in Lean (`Asym.J_second_order`, `Jmin_second_bounds`, `Jmin_second_order`, `Mmin_lower_second`; for a ≥ 64 `J_second_order_64`, `Mmin_lower_second_64`) and checked in exact rational arithmetic (`balanced_check.py`).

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
- The exact value (Theorem G4): density 1 − 1/a of the red above c, W₀ paying the red multiples, the triangle Fubini for the red tail, and the value of g*; the threshold lowered to a ≥ 128 with Lemmas R₂, H₂, F₂, and to a ≥ 64 with Lemmas H₃, F₃ and the identity β(c) = red[c, 2c]

## Rigour

| Part | Status |
|---|---|
| Lemmas 0, S, C, H, R, K, identities, main proof | Elementary. Constants written out (a₀(τ) = max(65536, 800/τ), discrete error 4n); each step checked numerically |
| Proposition T (second-order term, threshold class) | Elementary. Verified in Lean (lower bound `Asym.threshold_second_order`; matching upper bound 1 − 1/(2a+5) and the limit `JminThr_bounds`, `JminThr_second_order`). Only J(g*) = a/D is a symbolic computation (not formalised) |
| Theorem G4 (exact value, a ≥ 64) | Elementary, constants written out. Verified in Lean (`Asym.J_exact_64`, `Asym.Jmin_exact_64`, upper bound `Asym.J_star_opt`, discrete form `Asym.Mmin_lower_exact_64`, discrete upper bound `Asym.Mmin_upper_exact` for all a ≥ 2, both together `Asym.Mmin_exact_64`; earlier versions for a ≥ 32768 `Asym.J_exact` and a ≥ 128 `Asym.J_exact_128`); checked in exact rational arithmetic |
| Theorem G3 (third-order term) | Elementary, constants written out. Verified in Lean (`Asym.J_third_order`, upper bound `Asym.J_two_opt`, discrete form `Asym.Mmin_lower_third`); checked in exact rational arithmetic |
| Theorem G (second-order term, all colourings) | Elementary, constants written out. Verified in Lean (`Asym.J_second_order`, discrete form `Asym.Mmin_lower_second`); each step also checked in exact rational arithmetic |
| Lean 4 | Fully machine-checked (`mono-axay-z-asymptotic-lean4`, no sorry). The final statements are the discrete inequalities above (`Asym.Mmin_bounds`, `Asym.Mmin_lower_second`, `Asym.Mmin_lower_third`, `Asym.Mmin_lower_exact`) and Ĵ_min = a/D (`Asym.Jmin_exact`) |

**Limitations.**
- Exact values are proved for a = 2, 3, 4 (main part of the repository) and for a ≥ 64 (Theorem G4). The lower bound for 5 ≤ a ≤ 63 remains open. Where 64 comes from, and what would lower it further, is in `SECOND_ORDER.md` §8.9–8.10: this proof bottoms out near a = 60, where c ≥ 9/25 and β(c) ≤ c/8 in the main case bind; below that the error 2/a of Lemma S is too large compared with c ≈ 1/2.
- The constants 65536, 800 and 4, and 64 in Theorems G, G3 and G4, are not optimal. No independent expert review yet.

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
| `SECOND_ORDER.md` | Second-order term: its origin (exact computation), Proposition T (threshold class), loss decomposition of the earlier proof, Theorem G for all colourings (§6), Theorem G3, the third-order term (§7), and Theorem G4, the exact value (§8; the thresholds 128 and 64 in §8.8–8.9) (Korean) |
| `second_order.py`, `log_second_order.txt` | Exact computation of the effect of each boundary and of the one-parameter family; loss decomposition |
| `threshold_class_check.py`, `log_threshold_class_check.txt` | Checks the inequalities of Proposition T (exact rationals, 10698 threshold colourings) |
| `fuzzy_check.py`, `log_fuzzy_check.txt` | Blurred-boundary experiment (all worse than g*) |
| `balanced_check.py`, `log_balanced_check.txt` | Theorem G: the identities (B1), (B3), each inequality of the proof chain and the final bound (exact rationals) |
| `third_check.py`, `log_third_check.txt` | Theorem G3: the value of the two-threshold colouring, the inequalities (R), (P), Proposition G″ and the final bound (exact rationals) |
| `exact_check.py`, `log_exact_check.txt` | Theorem G4: J(g*) = a/D, the symbolic identities, the inequalities (W), (R′), (P′), (H′), Propositions G‴ and B, and J ≥ a/D on 1440 test colourings (exact rationals) |
| `discrete_upper_check.py`, `log_discrete_upper_check.txt` | The discrete upper bound: exact counts for the discrete g* (a = 2, …, 6) and for the colouring of the proof of `Mmin_upper_exact` at general n |
| `threshold_check.py`, `log_threshold_check.txt` | Theorem G4 for a ≥ 128 and a ≥ 64: every a-dependent inequality of each proof with the least a from which it holds, Lemmas R₂, H₂, H₃ on random colourings, the arithmetic lemmas (exact rationals) |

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
    python3 exact_check.py all           # about 1 minute (needs sympy)
    python3 threshold_check.py 250       # under 1 minute

## Records of earlier stages

- **Charging inequality (★).** It holds for every colouring:

      Ĵ ≥ (1/a)∫₀^{1/2}[μRR(ζ/a) + 2(1−μ)K] + 2(1−1/a)∫₀^{1/2}(1−q)K.

  It gives 1/(4a(2a+1)) for the ideal structure and is the prototype of Lemma C.
- **Block induction "Lemma F" (far blue dominance).** Replaced by Lemma H, which uses the half-red test; it is shorter and its constants do not depend on a.
- **Compactness proof of Lemma S.** It used weak-* compactness, density points and the Macbeath–Kneser inequality on the circle, and gave no explicit η(ε). Replaced by the elementary proof (η = ε²/16).
