**English** | [한국어](README.ko.md)

# Paper draft (English) + Korean summary

`axay_asymptotic.tex` / `axay_asymptotic.pdf` — *Monochromatic solutions of ax + ay = z: the leading term as a → ∞, with a formal proof* (draft, 2026-12-10, 14 pages, English).

**Korean summary (3 pages):** `axay_asymptotic_summary_ko.pdf` (source `axay_asymptotic_summary_ko.tex`). It covers the results, the outline of the proof and the Lean correspondence, and uses the theorem numbers of the English paper. Korean versions of the full proofs are `../asymptotic/PROOF_ASYMPTOTIC.md` and `../asymptotic/SECOND_ORDER.md`.

**Contents.**
- Main theorem: for every integer a ≥ 65536 and every n, (1 − 800/a)·n²/(8a⁶) − 4n ≤ M_a(n) ≤ n²/(8a⁶).
- The complete proof (discrete → continuum reduction, stability lemma, charging lemmas C, H and R, the ladder, case analysis).
- A description of the Lean formalisation with a correspondence table (`mono-axay-z-asymptotic-lean4`).
- Section 9: the second-order term −1/(2a) for colourings in which the non-multiples form a threshold.
  - Proposition 9.1: a simple colouring that only moves the first boundary of the multiples gives 8a²J ≤ 1 − 1/(2a+5). Hence also 8a²J_min ≤ 1 − 1/(2a+5) for the overall minimum.
  - Proposition 9.2: within the threshold class, 8a²J ≥ 1 − 1/(2a) − 1.001/a² (a ≥ 8192).
  - Both propositions and the limit a(1 − 8a²J_min,thr) → 1/2 are verified in Lean. Only the value J(g*) = a/D is a symbolic computation.
  - A more detailed Korean version is `../asymptotic/SECOND_ORDER.md`.
- The conjecture M_a(n) = n²/(a³D(a)) + O(n) and the companion results for a = 2, 3, 4 are mentioned as background only.

**Build.**

    pdflatex axay_asymptotic.tex
    pdflatex axay_asymptotic.tex
    xelatex axay_asymptotic_summary_ko.tex     # Korean summary
    xelatex axay_asymptotic_summary_ko.tex

The English paper uses only standard TeX Live packages (amsart, hyperref, xurl, booktabs, enumitem, alltt). The Korean summary needs XeLaTeX with `fontspec` and the fonts Noto Serif CJK KR, Noto Sans CJK KR and Noto Sans Mono CJK KR.

**To decide before submission.**
- Author name and affiliation: currently `\author{RO-BURa}` (see the `TODO` comment in the file).
- Acknowledgement: a sentence disclosing the use of an AI assistant is included. arXiv and others recommend disclosing AI use; the wording can be changed.
- References: please check the bibliographic data once more. Costello–Elvin (J. Comb. 2023) and De Loera et al. (arXiv:2410.21651) were checked against the originals; the others are standard references.
