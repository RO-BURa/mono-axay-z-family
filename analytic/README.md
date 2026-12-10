**English** | [한국어](README.ko.md)

# ax + ay = z — analytic results for all a (progress report)

Target theorem (conjecture). In a 2-colouring of {1,…,n}, the minimum number of monochromatic solutions (ordered pairs (x,y)) of ax+ay=z is

    n² / (a³ D(a)) · (1 + o(1)),   D(a) = 8a³ + 4a² − 2a + 1.

- a = 2, 3, 4 were proved with computer assistance in earlier work (`mono-axay-z-family`); a = 2 is also proved in Lean.
- **For a = 1 we get D = 11, exactly the n²/22 (unordered) of Schur triples.** So this family is a one-parameter variant of the Schur problem, and for a = 1 analytic proofs already exist (Schoen, Datskovsky).

The results in this folder are proved **for all a ≥ 2, symbolically (a ≥ 3) or by exact computation (a = 2)**. The computer is used only to check signs of polynomials.

## 0. Continuum model (x-scale s ∈ [0,1] = [1, n/a], w-scale w ∈ [0,1], z = a w)

- r(s): red density of all integers (x and y come from here).
- ρ(w): red density of the multiples a·w.
- Coupling: r(s) = ρ(s/a)/a + (1 − 1/a) q(s), where q, the density of the non-multiples, can be chosen freely.

The number of monochromatic solutions is M·(n/a)² + o(n²), and M has the following three equivalent forms (checked in exact rational arithmetic in `paired.py`).

1. M = 1/2 − 2∫R + ∬_{s+t≤1} r(s)r(t) − ∫ρ(w)(w − 2R(w)) dw,  where R(x) = ∫₀ˣ r.
2. **M = ∫₀¹ (ρ RR + (1−ρ) BB)(w) dw = ∫₀¹ min(RR, BB) dw + ∫₀^{1/a} |w − 2R(w)| · [ρ(w) has the "wrong" colour] dw.**
   - RR(w) and BB(w) are the masses of the representations of w as red+red and as blue+blue; RR − BB = 2R(w) − w.
   - The first term is the value when the colour of each sum may be chosen freely. The second term is the loss forced by the coupling.
3. **Datskovsky pairing identity** (pairing σ ↔ 1−σ):
   - M = 1/2 − R(1−R)/2 − (R + P − 2RP)/2 − ∫₀^{1/2} [dʳ(Eʳ + Eᵖ) + dᵖ Eʳ] dσ.
   - Here dʳ = r(σ) − r(1−σ), eʳ = 1 − r(σ) − r(1−σ), Eʳ(σ) = ∫_σ^{1/2} eʳ. The same formulas (with ρ̃(v) = ρ(1−v)) define dᵖ, eᵖ, Eᵖ for ρ.
   - For a = 1 (ρ = r) this reduces exactly to Datskovsky's formula M = 1/2 − (3/2)RB − D/4.

The optimal colouring g* (α = 4a²/D, β = (4a²+2a)/D, γ = (D−1)/D):
- Non-multiples: red on [0, β), blue after.
- Multiples: red at x-positions [0, α) ∪ [γ, 1], blue in between.
- Multiples that occur only as z (w > 1/a): all red.

The loss decomposes at g* as follows (exact).

    M* = 1/(aD) = (2a−1)²/(aD²)  [free part]  +  (8a² + 2)/D²  [coupling loss].

Most of the coupling loss, 8a²/D² = (α/a)²/2, is the cost of "small sums w < α/a near 0 being forced red".

## 1. Theorem A — first-order optimality (KKT), all a ≥ 2

`kkt_symbolic.py` (logs: `log_kkt_*`).

    ∂M/∂q(s) = 2(1−1/a) Λ(s),        Λ(s) = R(1−s) + P(1) − P(s) − (1−s)
    ∂M/∂ρ(w) = −(w − 2R(w)) + 2Λ(aw)·[aw ≤ 1]

At g*, Λ ≤ 0 on [0, β] and Λ ≥ 0 on [β, 1]. ∂M/∂ρ ≤ 0 on the red intervals and ≥ 0 on the blue ones.

Method of proof:
- All functions are piecewise linear, and every breakpoint is a rational function of a.
- **The order of the breakpoints does not change for a ≥ 3**; this is proved symbolically. For a = 2 the order differs, so it is handled separately by exact computation.
- The signs at both ends of each piece are proved through the signs of the coefficients of polynomials in t after substituting a = 3 + t.
- "Which piece contains which point" (33 cases) is also proved symbolically.

## 2. Theorem B — local optimality (second order), all a ≥ 2

`local_symbolic.py`, random checks in `test_local.py`.

**Theorem B.** If an admissible perturbation δ = (δq, δρ) satisfies ‖δρ‖₁ + (1−1/a)‖δq‖₁ ≤ 1/(3D), then M(g* + δ) ≥ 1/(aD).

Structure of the proof (everything checked symbolically):
- Since M is quadratic, the expansion is exact: M(g*+δ) − M* = ∫h_q|δq| + ∫h_ρ|δρ| + Q(δ).
  - h_q = 2(1−1/a)|Λ|, h_ρ = |∂M/∂ρ|.
  - Q = ∬_{s+t≤1} δr δr + 2∫δρ δR.
- There are four zeros: β and s = 1 (on the q side), α/a and γ/a (on the ρ side). The slopes are exactly 2(1−1/a), 2(1−1/a), 2a+1, 2a+1.
- The zones are β ± 1/D, [1−1/D, 1], α/a ± 1/(aD), [γ/a − 1/(aD), 1/a].
  - Each zone lies in a single linear piece of h.
  - The two kernels 1[s+t≤1] and 1[s<w] are constant on every pair of zones.
  - So the near part of Q is exactly (V_α + U_β)² + 2V_γ(V_α + U_β).
- Combined with the bathtub bound, the 3×3 matrix [[a+3/2, 1, 1], [1, a/(a−1)+1, 1], [1, 1, a+1/2]] is positive definite.
- In the far region h ≥ 2/D, and the tail error is |Q − Q_near| ≤ 6·m·m_F. Hence the radius is (2/D)/6 = 1/(3D).

## 3. Global proof — attempts (2026-12-10)

The global minimum theorem is **not proved yet**. This attempt produced the following.

### 3.1 New reformulation (rigorous): the decoupled problem J(r)

Fix the x-range density r. Then at each position s the colour μ(s) of the multiples can be chosen separately; the admissible interval is [a(r(s)−1+1/a), a·r(s)] ∩ [0,1]. For the sums that occur only as z (w > 1/a), we take the smaller of RR and BB. Hence

    min M = min_{r: [0,1]→[0,1] free} J(r),
    J(r) = ∫₀¹ min(RR, BB) dw + ∫₀^{1/a} |φ(w)|·π(w) dw,   φ = w − 2R(w),
    π(w) = (1 − a·r(aw))₊ (when φ > 0),   (a·r(aw) − a + 1)₊ (when φ < 0).

Now there is a single function r, and the coupling becomes **a penalty linking w and aw**. Checked (`jform.py`, `log_J_reformulation.txt`):
- J(g*) = 1/(aD), decomposed as (2a−1)²/(aD²) + (8a²+2)/D².
- M ≥ J(r) always holds on random coupled colourings.

### 3.2 Asymptotic structure

A threshold colouring with a single red→blue boundary (threshold b) has J = (b/a)²/2 + (1/a − 2b)²/2. Its minimum, at b = 2a/(4a²+1), is **1/(2a²(4a²+1)) = 1/(8a⁴ + 2a²)**.
- Compared with the conjectured value 1/(aD) = 1/(8a⁴ + 4a³ − 2a² + a), the ratio is 1 + O(1/a). So **the leading constant 1/(8a⁴) is determined by threshold colourings.**
- g* improves on this by a further O(1/a), by making the multiples blue on [α, β) and red on [γ, 1].
- Most of the cost, (α/a)²/2, comes from "small sums w < α/a being forced red because the region near 0 is red".

### 3.3 Paths that failed (negative results, all for a = 2)

1. **Lagrangian dualisation of the coupling.** With the KKT multiplier 2Λ* as the multiplier, the minimum of the Lagrangian over the free variables is about **−0.269** (M* = 0.0065). The gap is overwhelming (`log_lagrangian_gap_a2.txt`): the coupling cannot be handled by a linear multiplier.
2. **Relaxing the coupling to interval averages.** Imposing it only on the average over the 2 x-cells that correspond to one multiple cell already lets local search find M ≈ 0.00607 < M*. Coarser grouping is even worse: 0.00489, 0.00422 (`log_aggregated_coupling_a2.txt`). The coupling must be used **pointwise, down to the smallest scale**.
3. **Rearrangement.** The decreasing rearrangement of r does not always decrease J: it increased in 10 of 30 random cases, and the rearrangement of g* is worse too (`log_rearrangement_a2.txt`).
4. **Datskovsky's D-lemma.** Neither the original form (B²/2) nor the form sharpened by optimal control (2R(B−R)) is tight at g* (0.2406 < 0.2496 < 0.2886).

### 3.4 Interpretation

Datskovsky's pairing uses an **additive** symmetry (s ↔ 1−s). The coupling r(s) ↔ ρ(s/a) of this family is a **multiplicative** (scaling) relation, and it acts pointwise. An idea that handles both structures at once is needed. Two realistic paths remain.
- **(A) The asymptotic theorem lim_{a→∞} 8a⁴·M_min(a) = 1.** Starting from J(r), show stability (if min(RR,BB) is small then r is close to a threshold) and analyse the penalty precisely at the scales 1/(2a) and 1/(2a²). This looks feasible analytically, but long. **(Since done: see [`../asymptotic/`](../asymptotic/).)**
- **(B) Exact values.** A hybrid strategy: refine (A) for large a, and use computer assistance for small a (a = 2, 3, 4 done).

## Files

- `gstar.py`: the continuum model and g*; checks M(g*) = 1/(aD) exactly for a = 1…6.
- `kkt.py` (numerical), `kkt_symbolic.py` (Theorem A)
- `local_symbolic.py` (Theorem B), `test_local.py` (random checks)
- `paired.py`: checks the pairing identity (exact on g* and on random profiles)
- `jform.py` (the J reformulation), `lagr.py` (Lagrangian gap), `relax_blocks.py` (averaged-coupling relaxation), `jexplore.py` (rearrangement)
- `check_refined_datskovsky.py`: dynamic-programming check of the optimal-control limits (B²/2 or 2R(B−R)) that use only the diamond constraint
- `log_*.txt`

Reproduce: `python3 kkt_symbolic.py 3; python3 kkt_symbolic.py 2; python3 local_symbolic.py 3; python3 local_symbolic.py 2`
