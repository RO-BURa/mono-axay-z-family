**English** | [한국어](README.ko.md)

# Monochromatic solutions of ax + ay = z — the formula n²/(a³D(a)) proved for every a ≥ 1

Let M_a(n) be the minimum, over all 2-colourings of {1,…,n}, of the number of monochromatic
ordered solutions (x, y, z) ∈ [n]³ of ax + ay = z.

**Theorem (every a ≥ 1; Lean-verified, updated 2026-12-12).** For every integer a ≥ 1 and every n,

    |M_a(n) − n²/(a³·D(a))| ≤ 7(n + 1),      D(a) = 8a³ + 4a² − 2a + 1.

So the conjecture below is now a theorem for every a ≥ 1. The combined statement is
`Asym.Mmin_asymptotic_ge1` in `mono-axay-z-asymptotic-lean4` (file `Asym/Gap/AllGe1.lean`; no `sorry`, standard axioms only).
It is assembled from:

| a | lower bound | where |
|---|---|---|
| 1 | short new proof by sign dynamics (Schur triples, value n²/11 ordered) | paper v2 §13, Lean `Asym/Gap/One*.lean` |
| 2 | local lemma + far-region certificate | separate repository `mono-2x2y-z-lean4`, imported as `Far221/` |
| 3, 4 | local lemma + far-region certificate checked by the Lean kernel | `a34/`, Lean `Axay34/` |
| 5 … 63 | analytic: penalty identity, last-zero case split, first-order conditions | `gap_a5_127/proof_a5_127_v2.md`, Lean `Asym/Gap/` |
| ≥ 64 | analytic (balanced point) | `asymptotic/SECOND_ORDER.md` §8, Lean `Asym/Bal*.lean` |

The upper bound n²/(a³D) + 7n is `Asym.Mmin_upper_exact` for a ≥ 2 and an explicit colouring (red [1, 4t] ∪ (10t, 11t]) for a = 1.
The paper is `paper/axay_asymptotic_v2.pdf` (new Section 13); the earlier sections below describe how the
individual cases were found and are kept as they were.

**Theorem (a = 3, 4; computer-assisted).**

    M_3(n) = n²/6669 + O(n),      M_4(n) = n²/36416 + O(n).

For a = 5: n²/139281 − O(n) ≤ M_5(n) ≤ n²/136375 + O(n).

**Theorem (every a ≥ 64; analytic proof, `asymptotic/SECOND_ORDER.md` §8, paper Section 12).**

    M_a(n) = n²/(a³·D(a)) + O(n)      for every integer a ≥ 64,      D(a) = 8a³ + 4a² − 2a + 1,

and the continuum minimum is exactly J_min(a) = a/D(a) for every real a ≥ 64. So the conjecture below holds
for all a ≥ 64. Explicitly, n²/(a³D(a)) − 4n ≤ M_a(n) ≤ n²/(a³D(a)) + 7n for every integer a ≥ 64 (the upper
bound for every a ≥ 2). Both bounds and the equality J_min(a) = a/D(a) are fully verified in Lean
(`Asym.Mmin_exact_64`, `Asym.Mmin_upper_exact`, `Asym.Jmin_exact_64` in `mono-axay-z-asymptotic-lean4`; no `sorry`,
standard axioms only). The first proof needed a ≥ 32768; that threshold came only from generous constants in the
step that locates the threshold of a colouring, and re-tuning that step lowered it to 128 and then to 64 (`asymptotic/SECOND_ORDER.md` §8.8–8.9). The upper bound was first obtained by the symbolic computation of
part 1 below; the Lean proof uses the discrete form of g*, whose step colouring is exactly g* when n is a multiple of a²D(a).

**Theorem (a → ∞; analytic proof, `asymptotic/`).**

    lim_{a→∞} 8a⁶ · liminf_{n→∞} M_a(n)/n²  =  lim_{a→∞} 8a⁶ · limsup_{n→∞} M_a(n)/n²  =  1,

i.e. M_a(n) = (1 + o_a(1)) · n²/(8a⁶): the conjecture below is correct to leading order as a → ∞.
Quantitatively, for every integer a ≥ 65536 and every n,

    (1 − 800/a) · n²/(8a⁶) − 4n  ≤  M_a(n)  ≤  n²/(8a⁶).

This statement is fully verified in Lean 4 with no assumptions (separate repository
`mono-axay-z-asymptotic-lean4`, theorem `Asym.Mmin_bounds`; no `sorry`, standard axioms only).
A paper draft (English, 31 pages) and a Korean summary (4 pages) are in [`paper/`](paper/).

**Second- and third-order terms (intermediate steps; `asymptotic/SECOND_ORDER.md` §6–7, paper Sections 10–11).**
For every integer a ≥ 64 and every n (first proved for a ≥ 32768; for a ≥ 64 it now follows from the exact value),

    M_a(n)  ≥  (1 − 1/(2a) + 1/(2a²) − 2/a³) · n²/(8a⁶) − 4n,

and for the continuum problem 1 − 1/(2a) + 1/(2a²) − 2/a³ ≤ 8a²J_min(a) ≤ 4a²/(4a² + 2a − 1),
so a²·(8a²J_min − 1 + 1/(2a)) → 1/2. The conjecture below, 8a³/D(a) = 1 − 1/(2a) + 1/(2a²) − …, is therefore
correct up to its third term for all colourings. The proof measures the threshold at a balanced point, where every
defect of the colouring is charged exactly its linear cost; the third term is the cost of the red mass that the blue
multiples below the balanced point force above it. The upper bound comes from a colouring with two thresholds
(multiples red on [0, A), the other numbers red on [0, B)). Verified in Lean (`Asym.J_third_order`,
`Asym.Jmin_third_bounds`, `Asym.Mmin_lower_third`, and for a ≥ 64 `Asym.Mmin_lower_third_64`, in `mono-axay-z-asymptotic-lean4`). The second-order bound
1 − 1/(2a) − 1/a³ (`Asym.J_second_order`) is an intermediate step, and the exact theorem above sharpens both.

**Second-order term in the threshold class (earlier result; paper Section 9).** If the numbers not
divisible by a are coloured by a single threshold (multiples and large sums arbitrary), then for a ≥ 8192
the normalised continuum value satisfies 1 − 1/(2a) − 1.001/a² ≤ 8a²J. The minimum over this class is
1 − 1/(2a) + O(1/a²), matching the conjecture's 8a³/D(a) to second order: a·(1 − 8a²J_min,thr) → 1/2.
The lower bound, the matching upper bound 1 − 1/(2a+5) (a simpler colouring than g*) and the limit are verified
in Lean (`threshold_second_order`, `JminThr_bounds`, `JminThr_second_order` in `mono-axay-z-asymptotic-lean4`).
For all colourings the upper bound improves to 8a²J_min ≤ 1 − 1/(2a+5) (Lean: `Jmin_upper_second`).
The result above for all colourings supersedes this lower bound.

**Conjecture (all a ≥ 1).**

    M_a(n) = n² / (a³ · D(a)) + O(n),      D(a) = 8a³ + 4a² − 2a + 1.

Counting unordered solutions {x ≤ y} instead gives n²/(2a³D(a)) + O(n).

| a | D(a) | value (ordered) | status |
|---|---|---|---|
| 1 | 11 | n²/11 | Known theorem: Schur triples x + y = z, unordered n²/22 (Robertson–Zeilberger, Schoen). New short proof, **verified in Lean** |
| 2 | 77 | n²/616 | Proved, fully verified in Lean (separate repository `mono-2x2y-z-lean4`) |
| 3 | 247 | n²/6669 | **Proved** (computer-assisted, exact rational verification), **verified in Lean** |
| 4 | 569 | n²/36416 | **Proved** (computer-assisted, exact rational verification), **verified in Lean** |
| 5 … 63 | 1091, 1861, … | n²/(a³D) | **Proved** (analytic proof, `gap_a5_127/`), **verified in Lean**. Earlier: lower bound n²/139281 for a = 5 by SDP, local minimality of g* |
| **all a ≥ 64** | | n²/(a³D) | **Proved** (analytic proof, `asymptotic/SECOND_ORDER.md` §8). Lower bound, upper bound and J_min = a/D **verified in Lean** |
| all a ≥ 2 | | | Upper bound proved (symbolic computation; the discrete bound n²/(a³D) + 7n verified in Lean). KKT conditions and local optimality (radius 1/(3D)) of g* proved symbolically (`analytic/`) |
| a → ∞ | ≈ 8a³ | (1+o(1))·n²/(8a⁶) | **Leading term proved** (analytic proof, `asymptotic/`), error within 800/a for a ≥ 65536, **fully verified in Lean** (`mono-axay-z-asymptotic-lean4`). Second and third terms proved for all colourings (`asymptotic/SECOND_ORDER.md` §6–7), then the **exact value** J_min = a/D for a ≥ 64 (§8), all verified in Lean |

**The optimal colouring g*.** D = D(a); positions are fractions of n.
- Multiples of a: blue exactly on [4a/D, (8a²+4a−2)/D), red elsewhere.
- Non-multiples of a: blue from (4a+2)/D on, red below. Non-multiples above n/a occur in no solution.
- For a = 1 the boundaries become 4/11 and 10/11, which is the known optimal colouring for Schur triples (red 4n/11, blue 6n/11, red n/11).

## Relation to known results (literature search of 2026-12-09)
- De Loera, Ventura, Wang, Wesley (arXiv:2410.21651, DAM 2025), Theorem 1, give the upper bound n²/(2a⁴) with a residue colouring (only the multiples of a red). The authors note that it is not tight. Our value is about 4a² times smaller; for 3x + 3y = z it is n²/162 versus n²/6669.
- Costello–Elvin prove Ω(n²) for ax + ay = cz, without explicit constants.
- We found no reference giving the exact constant for ax + ay = z (a ≥ 3) or the formula above.

## What is proved

### 1. Upper bound: all a ≥ 2 (`symbolic_upper.py`)
- In the continuum limit the value of a colouring is (exact reduction, formula of the mono3 tool)

      c = ¼ [ 1/(2a²) + A(G,G) + 2B(G,g₀) ],   G = g₀/a + (a−1)g₁/a  (mean colour on [0,1/a])
      A(U,V) = ∬_{s+t≤1/a} U(s)V(t),   B(U,v) = ∬_{s+t≤1/a} U(s) v(a(s+t))

- In the coordinate σ = aD·s every breakpoint of every function is a polynomial in a. These 10 points come in the same order for all a ≥ 2: writing the gaps in b = a − 2, all coefficients are nonnegative and the constant terms are positive.
- Hence c is a single rational function for a ≥ 2, and sympy gives exactly 1/(a³D(a)).
- Exact counts for large n agree: #mono − n²/(a³D) is O(n) (`family_count.py`, a = 1…5).
- Verified in Lean for every integer a ≥ 2: M_a(n) ≤ n²/(a³D) + 7n (`Asym.Mmin_upper_exact` in `mono-axay-z-asymptotic-lean4`; `asymptotic/SECOND_ORDER.md` §8.6, `asymptotic/discrete_upper_check.py`).

### 2. Local minimum: a = 2…8 (`local_lemma_a.py`, `level_search.py`)
- Every colouring within L¹ mass r(a) of g* (or −g*) has F ≥ F*. The local density may take any value in [−1, 1] at each point.
- The radii are r(2) = 13/462, r(3) = 5/494, r(4) = 75/18208, r(5) = 9/4364, … (`logs/local_lemma_a.txt`).
- The proof generalises the local lemma for a = 2. Everything is checked in exact rational arithmetic.
  - Exact expansion F(g) − F* = ∫h₀|u₀| + ∫h₁|u₁| + Q(u), checked to hold exactly on random colourings (`test_expansion_a.py`, a = 2…5).
  - h ≥ 0, vanishing only at the three breakpoints of g* and at 1/a.
  - Around these four points we take zones. Outside them h ≥ h_far; inside, h grows with slope at least κ (bathtub).
  - On zone×zone blocks the kernel is constant, and the resulting 3×3 matrix is positive definite.
  - Bounding the remaining terms by c₁·m_N·m_F + (c₁/2)·m_F² gives r = h_far/c₁, with c₁ = 4λ(2λ + 4/a) and λ = (a−1)/a.

### 3. Exact value: a = 3, 4 (`prove_family.py`)
The proof has two parts, both checked in exact rational arithmetic.
- **Near region**: the local lemma of part 2 covers L¹ mass r around ±g*.
- **Far region**: an SDP dual certificate covers every colouring at mass at least r from both ±g*. The certificate's distance constraint ⟨wwᵀ, X⟩ ≤ (|Ω| − 2r)² uses the same r (w = cell length × g*).

| a | r | grid (relevant variables) | lower bound proved on the far region | F* | margin |
|---|---|---|---|---|---|
| 3 | 5/494 | `nu:24:3` (70) | F ≥ 0.000615662 | 4/6669 ≈ 0.000599790 | 2.6% |
| 4 | 75/18208 | `nu:32:4` (94) | F ≥ 0.000111023 | 1/9104 ≈ 0.000109842 | 1.1% |

- Together the two parts give F ≥ F* for every colouring (`logs/prove_a3.txt`, `logs/prove_a4.txt`).
- The discrete reduction #mono = (n²/4)·F(g_n) + O(n) is the standard argument with buckets {aj+1, …, aj+a}; for a = 2 this reduction is proved in Lean. Hence M_a(n) ≥ n²/(a³D) − O(n), and with part 1 the theorem follows.
- What the verifier (`verifyD_a.py`) does
  - It reassembles the quadratic form from the certificate's dual variables in rational arithmetic.
  - It proves positive semidefiniteness in two ways: float Cholesky (Higham error bound), and integer residual + Gershgorin.
  - It drops zero rows (unused variables) before checking; this does not affect semidefiniteness.
  - If the SDP dual solution is slightly infeasible, it repairs it by a diagonal shift and subtracts the cost from the lower bound.
- The relaxation inequality F(g) ≥ T + C + xᵀQx itself was also checked: each residue class was coloured at random, much more finely than the cells (so the cell means are fractional), and computed exactly (`test_validity_a.py`, `logs/validity_a3.txt`, `logs/validity_a4.txt`).

### 4. Lower bound for 5x + 5y = z (`certificates/certD_5_5_1_plain.json`)
- A certificate without distance constraint (r = 0) gives F ≥ 0.000028719070 for every colouring, hence M₅(n) ≥ n²/139281 − O(n) (`logs/verify_a5_lower.txt`).
  - "far region" in the verifier output means every colouring, since r = 0. The final "NOT sufficient" only says that the bound falls short of F*; the lower bound itself is proved.
- It is 2.1% below the conjectured n²/136375. The grid is `nu:40:5` (118 relevant variables).

### 5. All a ≥ 2: first-order and local optimality of g* (`analytic/`)
- The KKT (first-order) conditions are proved for all a ≥ 2: for a ≥ 3 through the signs of the coefficients of polynomials in t after substituting a = 3 + t, for a = 2 by exact computation.
- If a perturbation δ satisfies ‖δρ‖₁ + (1−1/a)‖δq‖₁ ≤ 1/(3D), then M(g* + δ) ≥ 1/(aD). This extends the local lemma of part 2 (a = 2…8) to all a.
- The folder also records attempts at a global proof via Datskovsky-style pairing, Lagrangians and relaxations (all failed, with reasons); see `analytic/README.md`.

### 6. a → ∞ and the exact value for a ≥ 64 (`asymptotic/`)
- This is the Theorem (a → ∞) above: an analytic proof that needs no computer calculation. The full proof is `asymptotic/PROOF_ASYMPTOTIC.md` (in Korean); the English version is the paper draft `paper/axay_asymptotic.pdf` (LaTeX source included).
- Four key tools:
  - The two-colour cancellation identity RR − BB = 2Q − ω (Q is the cumulative red mass). Whether red or blue is cheaper at a sum is decided by whether Q exceeds one half.
  - Stability: if the cost is small, the colouring is close to a threshold. This is proved elementarily by restricting pairs to the half square [0, X/2]² and by an excursion lemma: the "valleys" and "peaks" of the path P = 2Q − t take each other's room (η = ε²/16).
  - Threshold charging: each multiple near 0 pays either for "small sums red" or for "middle sums blue". With the threshold near ½ this gives exactly 1/(8a²).
  - Intermediate thresholds and "too wide red" cost a constant independent of a, so they are excluded.
- The constants are explicit: a₀(τ) = max(65536, 800/τ), and for a ≥ 65536 we have 1 − 800/a ≤ 8a²·J_min(a) ≤ 1. For the upper bound, the "first half red" colouring (red on [1, n/(2a²)] ∪ (n/a, n]) gives n²/(8a⁶) + O(n).
- Limitations: the asymptotic theorem itself does not give the exact value for each a (the exact value for a ≥ 64 is the last bullet). The constants 65536 and 800 are not optimal. No independent review yet.
- Lean: everything up to the discrete theorem (1 − 800/a)n²/(8a⁶) − 4n ≤ M_a(n) ≤ n²/(8a⁶) is machine-checked (separate repository `mono-axay-z-asymptotic-lean4`, no sorry, standard axioms only). It contains the discrete reduction (Lemma 0), Lemmas S, C, H, R, the ladder, the main proof and the upper-bound colouring.
- Each lemma was also checked numerically on grids (`asymptotic/asymptotic_checks.py`, `asymptotic/lemmaS_elementary_check.py`, log files).
- Second-order term (`asymptotic/SECOND_ORDER.md` §6): for a ≥ 32768 (and, as a consequence of the exact value, for a ≥ 64) every colouring has 8a²J ≥ 1 − 1/(2a) − 1/a³, and discretely M_a(n) ≥ (1 − 1/(2a) − 1/a³)n²/(8a⁶) − 4n. Stability is used once, at scale a; the threshold is then measured at a balanced point c (red mass of [0, 2c] exactly c), where the half-square bound becomes an identity that charges every defect exactly twice its distance to c. Verified in Lean (`Bal1`–`Bal7`) and checked step by step in exact rational arithmetic (`asymptotic/balanced_check.py`).
- Third-order term (`asymptotic/SECOND_ORDER.md` §7): for a ≥ 32768 (and, as a consequence of the exact value, for a ≥ 64) every colouring has 8a²J ≥ 1 − 1/(2a) + 1/(2a²) − 2/a³, and discretely M_a(n) ≥ (1 − 1/(2a) + 1/(2a²) − 2/a³)n²/(8a⁶) − 4n. At a balanced point the red mass above c equals the blue mass below c, so the blue multiples needed for the second-order term force red mass above c, whose linear cost is the third term. A colouring with two thresholds gives exactly 8a²J = 4a²/(4a² + 2a − 1), so the third term is 1/(2a²). Verified in Lean (`Bal8`–`Bal11`) and in exact rational arithmetic (`asymptotic/third_check.py`).
- **Exact value** (`asymptotic/SECOND_ORDER.md` §8): for every real a ≥ 64 every colouring has J ≥ a/D, and g* attains a/D, so J_min(a) = a/D; discretely n²/(a³D) − 4n ≤ M_a(n) ≤ n²/(a³D) + 7n, the upper bound for every a ≥ 2 (`Mmin_exact_64`, `Mmin_upper_exact`). Three places of the third-order proof are sharpened: the red above the balanced point c consists of non-multiples, whose density is at most 1 − 1/a; the red multiples in [c, 2c] and [2c, 1] are paid separately by the red-sum term W₀; and the outer red pairs created by the red tail of g* are counted exactly (triangle Fubini). The resulting lower bound c²/((a+1)(2a−1)) + a(1 − 2c)²/(2a+1) has minimum exactly a/D, attained at the balanced point of g*; in the remaining cases 8a²J ≥ 1. The first version needed a ≥ 32768 (`Bal12`–`Bal16`: `J_exact`, `Jmin_exact`, `Mmin_lower_exact`, `J_star_opt`). The threshold was then lowered to 128 (`SECOND_ORDER.md` §8.8, `Bal17`–`Bal21`: `J_exact_128`, `Jmin_exact_128`, `Mmin_lower_exact_128`): a version of Lemma R whose windows have constant size, a weaker hypothesis in Lemma H, a shorter window in the far-red lemma, and a crude form of the third-order bound when the half-red deficit is large. Then to 64 (§8.9, `Bal22`–`Bal24`: `J_exact_64`, `Jmin_exact_64`, `Mmin_lower_exact_64`): the core lemmas need only c > 0 and c ≥ 1/3 instead of c ≥ 2/5; Lemma H keeps the two error terms of the stability lemma apart; at a balanced point the blue mass below c equals the red mass of [c, 2c], so it is at most (c + 2)/a; and the crude form keeps its absorption terms. This proof bottoms out near a = 60. Checked in exact rational arithmetic (`asymptotic/exact_check.py`, `asymptotic/threshold_check.py`).

## How a = 3, 4 were solved
- The first attempt (uniform grid 1/48 plus the breakpoints) gave an SDP bound 8% below F*.
- The SDP optimum turned out to be a "blurred g*". Its top eigenvector correlates 0.98 with g*, but the diagonal entries of the cells near the breakpoints were 0.65–0.95. Almost all of the gap came from cut cell pairs of the x–y kernel (s + t ≤ 1/a) (−1.27·10⁻³).
- Refining [0, 1/a] enough removes the blur. For a = 3, width 1/72 brings the relaxation within about 5·10⁻⁷ of F* (`logs/grid_resolution_a3.txt`).
- To keep the number of variables down we used the non-uniform grid `nu:M:a`: width 1/(aM) on [0, 1/a] and 1/M elsewhere. Since s ↦ as maps fine grid points to coarse ones, every cut cell of the B kernel becomes diagonal.
- The SDP (`sdp_family.py`) puts only the relevant variables into the PSD matrix and drops unused triangle inequalities each round. For a = 4 an exact dual solution needed a larger objective scale and tighter tolerances (`SDP_OBJ_SCALE=10000 SDP_TIGHT=1`).
- As a grows, F* becomes small compared with the constant term 1/(2a²) (5% at a = 2, 1% at a = 3), so the required grid gets finer with a: roughly 1/3.5 of the first breakpoint 4a/D.
- Grid experiments for 4x + 4y = z (`logs/grid_experiments_a4.txt`)
  - A coarse z-grid not aligned with s ↦ as (`nu2:32:4:16`) gave a plain SDP value of about 60% of F* in round 3 (stopped before convergence). The aligned grid `nu:32:4` of the same fine width reaches F*: the alignment is decisive.
  - Adding points only right next to the breakpoints did not help (0.000109517 on `nu:24:4`, 0.000109525 in round 4 with 9 extra points).

## Where a = 5 is stuck (`logs/sdp_a5_attempts.txt`)
- On `nu:40:5` (118 variables) the plain SDP converged 2.1% below F*. With the distance constraint r = 9/4364 it was still 1.7% short.
- That solution is almost g* (top eigenvalue 116.9/118), with only three blurred cells next to the breakpoints. Adding points inside those three cells, the value was heading to the same place (0.00002868 in round 2, then stopped).
- The next finer grid `nu:48:5` (141 variables) has more than 100,000 triangle inequalities and exceeded the memory limit of this environment (about 6.3 GB). `sdp_clarabel.py`, which bypasses cvxpy, cut the memory nearly in half, but not enough. A first-order method (SCS) did not converge in 200,000 iterations.
- On a machine with more memory the same method (`nu:48:5` or `nu:56:5`) should be able to close a = 5.

## Computations supporting the conjecture
- Numerically optimising the three breakpoints gives 1/c exactly equal to the integer a³D(a) for a = 2…8; the formula was found from these values (`family_opt.py`).
- Moving the breakpoints slightly increases the value (`family_check.py`, exact rational arithmetic).
- The continuum problem was solved by coordinate descent from random starts on fine grids, with cell widths 1/741 and 1/1482 for a = 3 and 1/2276 for a = 4. All good starts converged to the same g* and value; no better colouring was found (`qsearch.py`, `logs/qsearch.txt`).
- Exact minima from integer programming agree with the counts of g* (`ilp_aa1.py`, `logs/ilp_aa1.txt`).
  - a = 3: 3, 6, 10, 14 at n = 180, 240, 300, 360.
  - a = 4: 6 at n = 640.

## Note: the same attempt for x + y = 2kz (k ≥ 2)
- The 4-block colouring (+ − + −) that colours all residue classes alike has value exactly 1/(k(k³ + 4k² + k + 1)) for all k ≥ 2. With E = 2k(k³+4k²+k+1) its breakpoints are (3k+1)/E, (2k²+5k+1)/E, 2k(k²+4k+1)/E (`symbolic_xyaz.py`, `check_xyaz.py`, `logs/xyaz_block.txt`).
  - For k = 2, 3 this is 1/54 and 1/201. These equal the upper bounds of the earlier mono3 work and are smaller than 7/256 and 11/1620 of De Loera et al.
- **But this is not optimal.** For x + y = 4z, a continuum local search that moves each residue class separately finds a better colouring. Small islands of the opposite colour appear near 0 at [1/72, 1/54], and the classes differ slightly near 7/108. Its value is c ≈ 0.0184554 ≈ 1/54.18, 0.34% below 1/54 (`qsearch_gen.py`, `logs/xyaz_qsearch.txt`).
- For x + y = 6z, searching down to cells of width 1/402 found nothing better than the 4-block colouring.
- So we make no conjecture for x + y = 2kz. For ax + ay = z, in contrast, the residue classes not divisible by a enter only through their average, and the local lemma rules out all small islands.

## Running (Python 3, numpy, scipy, sympy; cvxpy + clarabel only for generating SDPs)
```
python3 prove_family.py 3 certificates/certD_3_3_1_far.json   # a = 3 theorem: local lemma + far-region certificate (a few seconds)
python3 prove_family.py 4 certificates/certD_4_4_1_far.json   # a = 4 theorem
python3 verifyD_a.py certificates/certD_5_5_1_plain.json      # a = 5 lower bound F >= 0.000028719 (all colourings)
python3 test_validity_a.py certificates/certD_3_3_1_far.json 12   # check the relaxation inequality on fine random colourings
python3 symbolic_upper.py              # value of g* = 1/(a^3 D) for all a >= 2 (symbolic)
python3 family_check.py                # a = 2…8: exact values and breakpoint perturbations
python3 family_opt.py 2 3 4 5          # numerical optimisation of the breakpoints
python3 family_count.py                # exact counts for large n (a = 1…5)
python3 test_expansion_a.py 2 3 4 5    # expansion identity (exact)
python3 level_search.py 2 3 4 5 6 7 8  # find the radius of the local lemma (exact)
python3 qsearch.py 3 494 12            # local search for the continuum problem
python3 ilp_aa1.py 3 180 240 300 360   # exact minima for small n (integer programming)
python3 symbolic_xyaz.py               # x+y=2kz: value of the 4-block colouring (symbolic; not optimal)
python3 qsearch_gen.py 1 1 4 216 12 4/54   # x+y=4z: search for colourings better than 4-block
python3 asymptotic/asymptotic_checks.py 1  # numerical checks of the lemmas of the a → ∞ proof (about 1 s)
python3 asymptotic/lemmaS_elementary_check.py   # step-by-step check of the elementary proof of Lemma S (about 1 s)
(cd asymptotic && python3 exact_check.py all)   # exact value: J(g*) = a/D, the new inequalities (about 1 min, needs sympy)
(cd asymptotic && python3 discrete_upper_check.py)   # the discrete g*: exact counts n^2/(a^3 D) - 4a^2 t for n = a^2 D t (about 1 s)
(cd asymptotic && python3 threshold_check.py 250)   # a >= 128 and a >= 64: where each constant of the proofs starts to hold, Lemmas R2, H2, H3 (about 1 min)
(cd analytic && python3 kkt_symbolic.py 3 && python3 local_symbolic.py 3)   # all a >= 3: KKT and local optimality (symbolic)
```
Regenerating the certificates (cvxpy + Clarabel, about 4 GB of memory):
```
# a = 3: plain SDP -> certD_3_3_1_r0.json, then the distance constraint r = 5/494
python3 sdp_family.py 3 3 1 "nu:24:3:12/247,14/247,82/247" 0 "-1,1,-1;12/247,82/247|-1,1;14/247" 10 20000
python3 sdp_family.py 3 3 1 "nu:24:3:12/247,14/247,82/247" 5/494 "-1,1,-1;12/247,82/247|-1,1;14/247" 6 20000 certD_3_3_1_r0.json
# a = 4: same order, with higher accuracy for the far region
python3 sdp_family.py 4 4 1 "nu:32:4:16/569,18/569,142/569" 0 "-1,1,-1;16/569,142/569|-1,1;18/569" 10 20000
SDP_OBJ_SCALE=10000 SDP_TIGHT=1 python3 sdp_family.py 4 4 1 "nu:32:4:16/569,18/569,142/569" 75/18208 "-1,1,-1;16/569,142/569|-1,1;18/569" 0 20000 certD_4_4_1_r0.json
```
Lower-memory alternative: `sdp_clarabel.py` feeds the same model to Clarabel directly, without cvxpy. The certificate format is the same, so `verifyD_a.py` checks it unchanged. Triangle inequalities from a certificate on another grid can be imported as a starting point.
```
SDP_OBJ_SCALE=100000 python3 sdp_clarabel.py 5 5 1 "nu:40:5:20/1091,22/1091,218/1091" 0 "-1,1,-1;20/1091,218/1091|-1,1;22/1091" 14 20000
```
The far-region runs leave `certD_3_3_1_r5-494.json` and `certD_4_4_1_r75-18208.json`, which correspond to the two certificates in `certificates/`. Because of numerical error in the SDP solver, the values of regenerated certificates may differ slightly.

## Caveats
- The theorems for a = 3, 4 are computer-assisted proofs. The local lemma and the far-region certificates are checked in exact rational arithmetic, and the discrete → continuum reduction is the standard O(n) argument. All of a = 1 … 4 are now also verified in Lean (see the theorem at the top).
- The upper bound (all a ≥ 2) was first a symbolic computation of the continuum value; its discrete form M_a(n) ≤ n²/(a³D) + 7n is now verified in Lean (`Asym.Mmin_upper_exact`).
- The a → ∞ theorem (`asymptotic/`) is an analytic proof with explicit a₀ and rate (800/a), verified in Lean down to the discrete statement (`mono-axay-z-asymptotic-lean4`). The second- and third-order bounds (1 − 1/(2a) − 1/a³ and 1 − 1/(2a) + 1/(2a²) − 2/a³) and the exact value J_min(a) = a/D(a) with n²/(a³D) − 4n ≤ M_a(n) ≤ n²/(a³D) + 7n are verified in the same way, all for a ≥ 64. The constants 65536, 800 and 64 are not optimal; where 64 comes from and what would lower it is in `asymptotic/SECOND_ORDER.md` §8.9–8.10.
- The exact values for 5 ≤ a ≤ 63 are now proved (analytic proof in `gap_a5_127/`, verified in Lean). The SDP lower bound for a = 5 described above is no longer needed.
- Independent review is recommended.

**AI assistance.** The proofs, computations, Lean formalisations and documents in this repository were developed with substantial help from an AI assistant.
