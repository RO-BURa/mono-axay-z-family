**English** | [한국어](README.ko.md)

# Paper draft (English) + Korean summary

**Version 2 (2026-12-12): `axay_asymptotic_v2.tex` / `axay_asymptotic_v2.pdf` (33 pages) and `axay_asymptotic_summary_ko_v2.tex` / `.pdf` (5 pages).** Title: *… the exact constant for every a, with a formal proof*. New Section 13 proves the conjecture for every a ≥ 1: |M_a(n) − n²/(a³D(a))| ≤ 7(n+1) (Theorem 13.1, Lean `Asym.Mmin_asymptotic_ge1`). It contains a short proof for a = 1 (sign dynamics of the first-order conditions, 11c ≤ 1), the cases a = 2, 3, 4 (certificates checked by Lean) and an outline of the analytic proof for 5 ≤ a ≤ 63 (`../gap_a5_127/proof_a5_127_v2.md`). The abstract, the introduction, the Lean section and the concluding remarks are updated accordingly. Version 1 below is kept unchanged.

`axay_asymptotic.tex` / `axay_asymptotic.pdf` — *Monochromatic solutions of ax + ay = z: the exact constant for large a, with a formal proof* (draft, 2026-12-11, 31 pages, English).

**Korean summary (4 pages):** `axay_asymptotic_summary_ko.pdf` (source `axay_asymptotic_summary_ko.tex`). It covers the results, the outline of the proof and the Lean correspondence, and uses the theorem numbers of the English paper. Korean versions of the full proofs are `../asymptotic/PROOF_ASYMPTOTIC.md` and `../asymptotic/SECOND_ORDER.md`.

**Contents.**
- Main theorem: for every integer a ≥ 65536 and every n, (1 − 800/a)·n²/(8a⁶) − 4n ≤ M_a(n) ≤ n²/(8a⁶).
- Theorem 1.3 (the next two terms): for every integer a ≥ 64 and every n, M_a(n) ≥ (1 − 1/(2a) + 1/(2a²) − 2/a³)·n²/(8a⁶) − 4n.
- Theorem 1.5 (the exact constant): for every integer a ≥ 64 and every n, n²/(a³D(a)) − 4n ≤ M_a(n) ≤ n²/(a³D(a)) + 7n with D(a) = 8a³ + 4a² − 2a + 1 (the upper bound for every a ≥ 2), and the continuum minimum is exactly J_min(a) = a/D(a) for every real a ≥ 64. This proves the conjecture M_a(n) = n²/(a³D(a)) + O(n) for a ≥ 64.
- The complete proof (discrete ↔ continuum reduction in both directions, Lemma 2.3; stability lemma, charging lemmas C, H and R, the ladder, case analysis).
- A description of the Lean formalisation with a correspondence table (`mono-axay-z-asymptotic-lean4`).
- Section 9: the second-order term −1/(2a) for colourings in which the non-multiples form a threshold.
  - Proposition 9.1: a simple colouring that only moves the first boundary of the multiples gives 8a²J ≤ 1 − 1/(2a+5). Hence also 8a²J_min ≤ 1 − 1/(2a+5) for the overall minimum.
  - Proposition 9.2: within the threshold class, 8a²J ≥ 1 − 1/(2a) − 1.001/a² (a ≥ 8192).
  - Both propositions and the limit a(1 − 8a²J_min,thr) → 1/2 are verified in Lean. The value J(g*) = a/D is Proposition 12.2.
  - A more detailed Korean version is `../asymptotic/SECOND_ORDER.md`.
- Section 10: the second-order term for all colourings.
  - Theorem 10.1: for every real a ≥ 32768 (and, by Corollary 12.16, a ≥ 64) and every colouring, 8a²J ≥ 1 − 1/(2a) − 1/a³. Hence 1 − 1/(2a) − 1/a³ ≤ 8a²J_min ≤ 1 − 1/(2a+5) and a(1 − 8a²J_min) → 1/2.
  - The threshold is measured at a balanced point γ (Q(2γ) = γ). There the half-square bound becomes an identity (Lemma 10.4) that charges every defect exactly twice its distance to γ; Proposition 10.5 and the far-red Lemma 10.6 finish the proof.
  - Verified in Lean (`Asym.J_second_order`, `Asym.Mmin_lower_second`). The Korean version is §6 of `../asymptotic/SECOND_ORDER.md`.
- Section 11: the third-order term.
  - Theorem 11.1: for every real a ≥ 32768 (and, by Corollary 12.16, a ≥ 64) and every colouring, 8a²J ≥ 1 − 1/(2a) + 1/(2a²) − 2/a³. Theorem 1.3 is its discrete form.
  - Proposition 11.2: a colouring with two thresholds (multiples red on [0, A), non-multiples red on [0, B)) has 8a²J = 4a²/(4a² + 2a − 1). Hence a²(8a²J_min − 1 + 1/(2a)) → 1/2 (Corollary 11.3).
  - The third term is the cost of the red mass that the blue multiples below the balanced point force above it (Lemmas 11.4, 11.5).
  - Verified in Lean (`Asym.J_third_order`, `Asym.Jmin_third_bounds`, `Asym.Jmin_third_order`, `Asym.Mmin_lower_third`). The Korean version is §7 of `../asymptotic/SECOND_ORDER.md`.
- Section 12: the exact value.
  - Theorem 12.1: for every real a ≥ 64 and every colouring, J ≥ a/D(a). Proposition 12.2: the colouring g* (multiples red on [0, 4a³/D) and on the tail [a(1 − 1/D), a], non-multiples red on [0, (4a³ + 2a²)/D)) has J = a/D. Hence J_min(a) = a/D(a) (Corollary 12.3 = Theorem 1.5). The discrete upper bound n²/(a³D) + 7n (proof of Corollary 12.3) uses the discrete g*: for n = a²D(a)t its thresholds fall on block ends, so its step densities are g* off a countable set, and the second inequality of Lemma 2.3 applies.
  - Three refinements of Section 11: the red above the balanced point has density at most 1 − 1/a (Lemma 12.5); the red multiples are paid by the red-sum term W₀ (Lemma 12.4); the outer red pairs of the red tail are counted exactly by a triangle Fubini argument (Lemma 12.7). The resulting bound has its minimum exactly a/D at the balanced point of g* (Lemma 12.9); the other cases give 8a²J ≥ 1.
  - From 32768 to 128 (end of Section 12): Lemma R with windows of constant size (Lemma 12.11), Lemma H with the weaker hypothesis 2e ≤ b (Lemma 12.12), the far-red lemma for a ≥ 108 (Lemma 12.13), and a crude form of Proposition 11.6 for a large half-red deficit (Lemma 12.14) redo Steps 1–4 for a ≥ 128 (Proposition 12.15). Corollary 12.16 extends Theorems 10.1, 11.1 and 1.3 to a ≥ 64.
  - From 128 to 64 (end of Section 12): Lemma H with separate errors for the blue below and the red above the threshold (Lemma 12.17), the identity β(γ) = Red_r([γ, 2γ]) at a balanced point, which gives β(γ) ≤ (γ + 2)/a (Lemma 12.18), the far-red lemma for a ≥ 64 (Lemma 12.19), and Proposition 11.6 for γ ≥ 1/3 in a crude form that keeps the absorption terms (Lemma 12.20) redo Steps 1–4 for a ≥ 64 (Proposition 12.21).
  - Verified in Lean (`Asym.J_exact_64`, `Asym.Jmin_exact_64`, `Asym.Mmin_lower_exact_64`, `Asym.J_star_opt`, the discrete upper bound `Asym.Mmin_upper_exact`, both bounds `Asym.Mmin_exact_64`; the earlier versions for a ≥ 32768 and a ≥ 128 are `Asym.J_exact` and `Asym.J_exact_128`). The Korean version is §8 of `../asymptotic/SECOND_ORDER.md` (the thresholds 128 and 64 in §8.8–8.9).
- The companion results for a = 2, 3, 4 are mentioned as background only. The lower bound for 5 ≤ a ≤ 63 remains open (concluding remarks); the upper bound holds for every a ≥ 2.

**Build.**

    pdflatex axay_asymptotic.tex
    pdflatex axay_asymptotic.tex
    xelatex axay_asymptotic_summary_ko.tex     # Korean summary
    xelatex axay_asymptotic_summary_ko.tex

The English paper uses only standard TeX Live packages (amsart, hyperref, xurl, booktabs, enumitem, alltt, needspace, longtable). The Korean summary needs XeLaTeX with `fontspec` and the fonts Noto Serif CJK KR, Noto Sans CJK KR and Noto Sans Mono CJK KR.

**To decide before submission.**
- Author name and affiliation: currently `\author{RO-BURa}` (see the `TODO` comment in the file).
- Acknowledgement: a sentence disclosing the use of an AI assistant is included. arXiv and others recommend disclosing AI use; the wording can be changed.
- References: please check the bibliographic data once more. Costello–Elvin (J. Comb. 2023) and De Loera et al. (arXiv:2410.21651) were checked against the originals; the others are standard references.
