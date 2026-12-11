/-
  Axay34.CellBound@A@ — the per-pair lower bound of the cell inequality for a = @A@: for every pair
  of cells and every kernel type, the weighted pair integral is at least the quadratic lower bound
  whose coefficients (Axay34.CellCoef@A@) assemble to the certificate's Q and C.
  Ported from the a = 2 formalization; written with AI Assistant.
-/
import Axay34.CellFacts@A@
import Axay34.CellCheck@A@

open MeasureTheory Set Axay34.Cell

noncomputable section

namespace Axay34.@NS@.Cl

variable {g0 g1 : ℝ → ℝ}

/-! ## Validity data, unpacked -/

structure VE (τ c d : ℕ) (e : CutE) : Prop where
  r0 : 0 ≤ e.r0
  r1 : 0 ≤ e.r1
  r3 : 0 ≤ e.r3
  rs : e.r0 + e.r1 + e.r3 = 1
  ma0 : muOK e.ma0 = true
  ma1 : muOK e.ma1 = true
  mb0 : muOK e.mb0 = true
  mb1 : τ = 0 → muOK e.mb1 = true
  k0 : 0 ≤ e.k0
  k1 : 0 ≤ e.k1
  ks : e.k0 + e.k1 = 1
  gc : 0 ≤ e.gc
  gd : 0 ≤ e.gd
  W : 1/2 ≤ e.W
  chkC : checkV (alC τ d - beC τ * Pq c) (alC τ d - lenQ d - beC τ * Pq c) (beC τ * lenQ c) e.gc = true
  chkD : checkV (alD τ c - beD τ * Pq d) (alD τ c - lenQ c - beD τ * Pq d) (beD τ * lenQ d) e.gd = true

lemma VE_of {τ c d : ℕ} {e : CutE} (h : validE τ c d e = true) : VE τ c d e := by
  unfold validE at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun h0 => h8.resolve_left (not_not.mpr h0), h9, h10, h11, h12,
    h13, h14, h15, h16⟩

def muOf (l : List ℚ) : MuR :=
  ⟨(mu l 0 : ℝ), (mu l 1 : ℝ), (mu l 2 : ℝ), (mu l 3 : ℝ), (mu l 4 : ℝ), (mu l 5 : ℝ)⟩

lemma muOf_ok {l : List ℚ} (h : muOK l = true) : (muOf l).ok := by
  unfold muOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hs⟩ := h
  simp only [MuR.ok, muOf]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
    by exact_mod_cast h4, by exact_mod_cast h5, by exact_mod_cast hs⟩

lemma ths_vals : ths 0 = 1/100 ∧ ths 1 = 3/100 ∧ ths 2 = 1/10 ∧ ths 3 = 3/10 ∧ ths 4 = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma muOf_sth (l : List ℚ) : (muOf l).sth = ((Sth l : ℚ) : ℝ) := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := ths_vals
  simp only [MuR.sth, muOf, Sth, t0, t1, t2, t3, t4]
  push_cast; ring

lemma muOf_sinv (l : List ℚ) : (muOf l).sinv = ((Sinv l : ℚ) : ℝ) := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := ths_vals
  simp only [MuR.sinv, muOf, Sinv, t0, t1, t2, t3, t4]
  push_cast; ring

/-! ## The lower bound of one pair -/

def LBval (τ c d : ℕ) (X0 X1 Y0 Y1 : ℝ) : ℝ :=
  (crossQ τ c d : ℝ) * ((X0 + @W@ * X1) * (if τ = 0 then Y0 + @W@ * Y1 else Y0)) + (constQ τ c d : ℝ)
    - (lcQ τ c d 0 : ℝ) * (1 - X0 ^ 2) - (lcQ τ c d 1 : ℝ) * (1 - X1 ^ 2)
    - (ecQ τ c d : ℝ) * (if τ = 0 then Y0 + @W@ * Y1 else Y0) ^ 2
    - (ldQ τ c d 0 : ℝ) * (1 - Y0 ^ 2) - (ldQ τ c d 1 : ℝ) * (1 - Y1 ^ 2)
    - (edQ τ c d : ℝ) * (X0 + @W@ * X1) ^ 2

lemma wQ0 : wQ 0 = 1 := rfl
lemma wQ1 : wQ 1 = @W@ := rfl
lemma nrQ_xy (r : ℕ) : nrQ 0 r = wQ r * @A@ := rfl
lemma nrQ_xz {τ : ℕ} (hτ : τ ≠ 0) (r : ℕ) : nrQ τ r = wQ r := by simp [nrQ, hτ]
lemma nqQ_xy (q : ℕ) : nqQ 0 q = wQ q * @A@ := rfl
lemma nqQ_xz {τ : ℕ} (hτ : τ ≠ 0) (q : ℕ) : nqQ τ q = @A@ := by simp [nqQ, hτ]
lemma nRQ_xy : nRQ 0 = @AA@ := rfl
lemma nRQ_xz {τ : ℕ} (hτ : τ ≠ 0) : nRQ τ = @A@ := by simp [nRQ, hτ]

lemma crossQ_cut {τ c d : ℕ} (h : cls τ c d = 2) :
    crossQ τ c d = (cutData τ c d).r1 * fullQ c d + (cutData τ c d).r3 * arQ τ c d := by
  simp [crossQ, h]
lemma constQ_cut {τ c d : ℕ} (h : cls τ c d = 2) :
    constQ τ c d = -(cutData τ c d).r0 * arQ τ c d * nRQ τ
      - (cutData τ c d).r1 * (fullQ c d - arQ τ c d) * nRQ τ := by
  simp [constQ, h]
lemma lcQ_cut0 {τ c d : ℕ} (h : cls τ c d = 2) :
    lcQ τ c d 0 = (cutData τ c d).r3 * (cutData τ c d).gc * lenQ c *
        (mu (cutData τ c d).ma0 0 * nrQ τ 0 + Sth (cutData τ c d).ma0)
      + (cutData τ c d).r3 * (cutData τ c d).W * fullQ c d * (cutData τ c d).k0 * nrQ τ 0 := by
  simp [lcQ, h]
lemma lcQ_cut1 {τ c d : ℕ} (h : cls τ c d = 2) :
    lcQ τ c d 1 = (cutData τ c d).r3 * (cutData τ c d).gc * lenQ c *
        (mu (cutData τ c d).ma1 0 * nrQ τ 1 + Sth (cutData τ c d).ma1)
      + (cutData τ c d).r3 * (cutData τ c d).W * fullQ c d * (cutData τ c d).k0 * nrQ τ 1 := by
  simp [lcQ, h]
lemma ecQ_cut {τ c d : ℕ} (h : cls τ c d = 2) :
    ecQ τ c d = (cutData τ c d).r3 * (cutData τ c d).gc * lenQ c *
      (Sinv (cutData τ c d).ma0 + wQ 1 * wQ 1 * Sinv (cutData τ c d).ma1) := by
  simp only [ecQ, h, ite_true]
lemma ldQ_cut0 {τ c d : ℕ} (h : cls τ c d = 2) :
    ldQ τ c d 0 = (cutData τ c d).r3 * (cutData τ c d).gd * lenQ d *
        (mu (cutData τ c d).mb0 0 * nqQ τ 0 + Sth (cutData τ c d).mb0)
      + (cutData τ c d).r3 * (cutData τ c d).W * fullQ c d * (cutData τ c d).k1 * nqQ τ 0 := by
  simp [ldQ, h]
lemma ldQ_cut1 {c d : ℕ} (h : cls 0 c d = 2) :
    ldQ 0 c d 1 = (cutData 0 c d).r3 * (cutData 0 c d).gd * lenQ d *
        (mu (cutData 0 c d).mb1 0 * nqQ 0 1 + Sth (cutData 0 c d).mb1)
      + (cutData 0 c d).r3 * (cutData 0 c d).W * fullQ c d * (cutData 0 c d).k1 * nqQ 0 1 := by
  simp [ldQ, h]
lemma ldQ_B1 {τ c d : ℕ} (hτ : τ ≠ 0) : ldQ τ c d 1 = 0 := by
  simp [ldQ, hτ]
lemma edQ_cut0 {c d : ℕ} (h : cls 0 c d = 2) :
    edQ 0 c d = (cutData 0 c d).r3 * (cutData 0 c d).gd * lenQ d *
      (Sinv (cutData 0 c d).mb0 + wQ 1 * wQ 1 * Sinv (cutData 0 c d).mb1) := by
  simp only [edQ, h, ite_true]
lemma edQ_cutB {τ c d : ℕ} (hτ : τ ≠ 0) (h : cls τ c d = 2) :
    edQ τ c d = (cutData τ c d).r3 * (cutData τ c d).gd * lenQ d * Sinv (cutData τ c d).mb0 := by
  simp [edQ, h, hτ]

lemma arA_eq {c d : ℕ} (hc : c < @M@) (hd : d < @M@) (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@))
    (hds : cellS d ⊆ Icc (0:ℝ) (1/@A@)) : A @A@ (one c) (one d) = ((arQ 0 c d : ℚ) : ℝ) := by
  rw [A_one_one hc hd hcs hds,
    int_clampF (by norm_num : (0:ℝ) < 1) (sub_nonneg.2 (PR_lt hd).le) (PR_lt hc).le]
  simp only [arQ, alC, beC, posQ, lenQ, ite_true]
  push_cast
  unfold PR
  ring

lemma arB_eq {τ c d : ℕ} (hτ : τ ≠ 0) (hc : c < @M@) (hd : d < @M@)
    (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@)) (hds : cellS d ⊆ Icc (0:ℝ) 1) :
    B @A@ (one c) (one d) = ((arQ τ c d : ℚ) : ℝ) := by
  rw [B_one_one hc hd hcs hds,
    int_clampF (by norm_num : (0:ℝ) < @A@) (sub_nonneg.2 (PR_lt hd).le) (PR_lt hc).le]
  simp only [arQ, alC, beC, posQ, lenQ, hτ, ite_false]
  push_cast
  unfold PR
  ring

/-! ## Cut pairs -/

lemma lenQ_nonnegR {k : ℕ} (hk : k < @M@) : (0:ℝ) ≤ (lenQ k : ℝ) := by
  rw [lenR]; linarith [PR_lt hk]

lemma lenQ_nonneg {k : ℕ} (hk : k < @M@) : 0 ≤ lenQ k := by
  unfold lenQ; linarith [gmono k hk]

set_option maxHeartbeats 2000000 in
theorem pair_xy (hg : Adm g0 g1) {c d : ℕ} (hc : c < @M@) (hd : d < @M@) (hcut : cls 0 c d = 2) :
    LBval 0 c d (mN g0 g1 0 c) (mN g0 g1 1 c) (mN g0 g1 0 d) (mN g0 g1 1 d)
      ≤ A @A@ (ucell g0 g1 0 c) (ucell g0 g1 0 d) + @W@ * A @A@ (ucell g0 g1 0 c) (ucell g0 g1 1 d)
        + @W@ * A @A@ (ucell g0 g1 1 c) (ucell g0 g1 0 d) + @W@ ^ 2 * A @A@ (ucell g0 g1 1 c) (ucell g0 g1 1 d) := by
  have hne := cls0_cut hcut
  have hcq : Pq c < 1/@A@ := by
    have := Pq_nonneg (k := d) (by omega); linarith [not_le.mp hne]
  have hdq : Pq d < 1/@A@ := by
    have := Pq_nonneg (k := c) (by omega); linarith [not_le.mp hne]
  have hcs := cellS_sub_half hc (gP_half c hc hcq)
  have hds := cellS_sub_half hd (gP_half d hd hdq)
  have V := VE_of (valid_of (τ := 0) (by norm_num) hc hd hcut)
  have har := arA_eq hc hd hcs hds
  have hE : ∀ r < 2, |A @A@ (dev g0 g1 r c) (one d)|
      ≤ ((cutData 0 c d).gc : ℝ) * (lenQ c : ℝ) * (1 - mN g0 g1 r c ^ 2) := by
    intro r _
    rw [A_dev_one hg r hc hd hcs hds]
    exact bathtub_cell hg r hc (α := alC 0 d) (β := beC 0) (H := lenQ d) (by norm_num [beC])
      (lenQ_nonneg hd) V.chkC (by simp [alC, PR]) (by simp [beC]) (lenR d)
  have hF : ∀ q < 2, |A @A@ (one c) (dev g0 g1 q d)|
      ≤ ((cutData 0 c d).gd : ℝ) * (lenQ d : ℝ) * (1 - mN g0 g1 q d ^ 2) := by
    intro q _
    rw [A_one_dev hg q hc hd hcs hds]
    exact bathtub_cell hg q hd (α := alD 0 c) (β := beD 0) (H := lenQ c) (by norm_num [beD])
      (lenQ_nonneg hc) V.chkD (by simp [alD, PR]) (by simp [beD]) (lenR c)
  have alg := alg_xy (w := (@W@:ℝ)) (X := fun r => mN g0 g1 r c) (Y := fun q => mN g0 g1 q d)
    (E := fun r => A @A@ (dev g0 g1 r c) (one d)) (F := fun q => A @A@ (one c) (dev g0 g1 q d))
    (J := fun r q => A @A@ (ucell g0 g1 r c) (ucell g0 g1 q d))
    (Z := fun r q => A @A@ (dev g0 g1 r c) (dev g0 g1 q d))
    (ar := ((arQ 0 c d : ℚ) : ℝ)) (lc := ((lenQ c : ℚ) : ℝ)) (ld := ((lenQ d : ℚ) : ℝ))
    (gc := ((cutData 0 c d).gc : ℝ)) (gd := ((cutData 0 c d).gd : ℝ)) (W := ((cutData 0 c d).W : ℝ))
    (r0 := ((cutData 0 c d).r0 : ℝ)) (r1 := ((cutData 0 c d).r1 : ℝ))
    (r3 := ((cutData 0 c d).r3 : ℝ)) (k0 := ((cutData 0 c d).k0 : ℝ))
    (k1 := ((cutData 0 c d).k1 : ℝ))
    (ma0 := muOf (cutData 0 c d).ma0) (ma1 := muOf (cutData 0 c d).ma1)
    (mb0 := muOf (cutData 0 c d).mb0) (mb1 := muOf (cutData 0 c d).mb1) (by norm_num)
    (fun r _ => mN_bd hg r hc) (fun q _ => mN_bd hg q hd) (lenQ_nonnegR hc) (lenQ_nonnegR hd)
    (by exact_mod_cast V.gc) (by exact_mod_cast V.gd) (by have := qR V.W; push_cast at this; exact this)
    (by exact_mod_cast V.r0) (by exact_mod_cast V.r1) (by exact_mod_cast V.r3)
    (by exact_mod_cast V.rs) (by exact_mod_cast V.k0) (by exact_mod_cast V.k1)
    (by exact_mod_cast V.ks)
    (muOf_ok V.ma0) (muOf_ok V.ma1) (muOf_ok V.mb0) (muOf_ok (V.mb1 rfl))
    (fun r _ q _ => by beta_reduce; rw [A_decomp hg, har])
    (fun r _ q _ => by beta_reduce; rw [← har]; exact A_B1a hg r q c d)
    (fun r _ q _ => by
      beta_reduce; have := A_B1b hg r q hc hd hcs hds; rw [har] at this; exact this)
    hE hF
    (fun r _ q _ => A_cross_dev hg r q hc hd hcs hds)
  refine le_trans (le_of_eq ?_) alg
  rw [muOf_sth, muOf_sth, muOf_sth, muOf_sth, muOf_sinv, muOf_sinv, muOf_sinv, muOf_sinv]
  unfold LBval
  rw [crossQ_cut hcut, constQ_cut hcut, lcQ_cut0 hcut, lcQ_cut1 hcut, ecQ_cut hcut, ldQ_cut0 hcut,
    ldQ_cut1 hcut, edQ_cut0 hcut, nrQ_xy, nrQ_xy, nqQ_xy, nqQ_xy, nRQ_xy, wQ0, wQ1]
  simp only [muOf, fullQ, ite_true]
  push_cast
  ring

set_option maxHeartbeats 2000000 in
theorem pair_xz (hg : Adm g0 g1) {τ : ℕ} (hτ : τ ≠ 0) (hτ3 : τ < 3) {c d : ℕ} (hc : c < @M@)
    (hd : d < @M@) (hcut : cls τ c d = 2) :
    LBval τ c d (mN g0 g1 0 c) (mN g0 g1 1 c) (mN g0 g1 0 d) (mN g0 g1 1 d)
      ≤ B @A@ (ucell g0 g1 0 c) (ucell g0 g1 0 d) + @W@ * B @A@ (ucell g0 g1 1 c) (ucell g0 g1 0 d) := by
  have hne := clsB_cut hτ hcut
  have hcq : Pq c < 1/@A@ := by
    have := Pq_le_one (k := d+1) (by omega); linarith [not_le.mp hne]
  have hcs := cellS_sub_half hc (gP_half c hc hcq)
  have hds := cellS_sub01 hd
  have V := VE_of (valid_of hτ3 hc hd hcut)
  have har := arB_eq hτ hc hd hcs hds
  have hE : ∀ r < 2, |B @A@ (dev g0 g1 r c) (one d)|
      ≤ ((cutData τ c d).gc : ℝ) * (lenQ c : ℝ) * (1 - mN g0 g1 r c ^ 2) := by
    intro r _
    rw [B_dev_one hg r hc hd hcs hds]
    exact bathtub_cell hg r hc (α := alC τ d) (β := beC τ) (H := lenQ d) (by simp [beC, hτ])
      (lenQ_nonneg hd) V.chkC (by simp [alC, hτ, PR]) (by simp [beC, hτ]) (lenR d)
  have hF : |B @A@ (one c) (dev g0 g1 0 d)|
      ≤ ((cutData τ c d).gd : ℝ) * (lenQ d : ℝ) * (1 - mN g0 g1 0 d ^ 2) := by
    rw [B_one_dev hg 0 hc hd hcs hds, abs_neg]
    exact bathtub_cell hg 0 hd (α := alD τ c) (β := beD τ) (H := lenQ c) (by simp [beD, hτ])
      (lenQ_nonneg hc) V.chkD (by simp [alD, hτ, PR]) (by simp [beD, hτ]) (lenR c)
  have alg := alg_xz (w := (@W@:ℝ)) (X := fun r => mN g0 g1 r c) (Y0 := mN g0 g1 0 d)
    (E := fun r => B @A@ (dev g0 g1 r c) (one d)) (F0 := B @A@ (one c) (dev g0 g1 0 d))
    (J := fun r => B @A@ (ucell g0 g1 r c) (ucell g0 g1 0 d))
    (Z := fun r => B @A@ (dev g0 g1 r c) (dev g0 g1 0 d))
    (ar := ((arQ τ c d : ℚ) : ℝ)) (lc := ((lenQ c : ℚ) : ℝ)) (ld := ((lenQ d : ℚ) : ℝ))
    (gc := ((cutData τ c d).gc : ℝ)) (gd := ((cutData τ c d).gd : ℝ)) (W := ((cutData τ c d).W : ℝ))
    (r0 := ((cutData τ c d).r0 : ℝ)) (r1 := ((cutData τ c d).r1 : ℝ))
    (r3 := ((cutData τ c d).r3 : ℝ)) (k0 := ((cutData τ c d).k0 : ℝ))
    (k1 := ((cutData τ c d).k1 : ℝ))
    (ma0 := muOf (cutData τ c d).ma0) (ma1 := muOf (cutData τ c d).ma1)
    (mb0 := muOf (cutData τ c d).mb0) (by norm_num)
    (fun r _ => mN_bd hg r hc) (mN_bd hg 0 hd) (lenQ_nonnegR hc) (lenQ_nonnegR hd)
    (by exact_mod_cast V.gc) (by exact_mod_cast V.gd) (by have := qR V.W; push_cast at this; exact this)
    (by exact_mod_cast V.r0) (by exact_mod_cast V.r1) (by exact_mod_cast V.r3)
    (by exact_mod_cast V.rs) (by exact_mod_cast V.k0) (by exact_mod_cast V.k1)
    (by exact_mod_cast V.ks)
    (muOf_ok V.ma0) (muOf_ok V.ma1) (muOf_ok V.mb0)
    (fun r _ => by beta_reduce; rw [B_decomp hg, har])
    (fun r _ => by beta_reduce; rw [← har]; exact B_B1a hg r 0 c d)
    (fun r _ => by
      beta_reduce; have := B_B1b hg r 0 hc hd hcs hds; rw [har] at this; exact this)
    hE hF
    (fun r _ => B_cross_dev hg r 0 hc hd hcs hds)
  refine le_trans (le_of_eq ?_) alg
  rw [muOf_sth, muOf_sth, muOf_sth, muOf_sinv, muOf_sinv, muOf_sinv]
  unfold LBval
  rw [crossQ_cut hcut, constQ_cut hcut, lcQ_cut0 hcut, lcQ_cut1 hcut, ecQ_cut hcut, ldQ_cut0 hcut,
    ldQ_B1 hτ, edQ_cutB hτ hcut, nrQ_xz hτ, nrQ_xz hτ, nqQ_xz hτ, nRQ_xz hτ, wQ0, wQ1]
  simp only [muOf, fullQ, hτ, ite_false]
  push_cast
  ring

end Axay34.@NS@.Cl
