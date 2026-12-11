/-
  Axay34.CellMain@A@ — for a = @A@: F is decomposed into cell pairs and every pair is bounded below
  (Axay34.CellBound@A@).  Ported from the a = 2 formalization; written with AI Assistant.
-/
import Axay34.CellBound@A@

open MeasureTheory Set Finset Axay34.Cell

noncomputable section

namespace Axay34.@NS@.Cl

variable {g0 g1 : ℝ → ℝ}

/-! ## Uncut pairs and the unified per-pair bound -/

lemma LBval_empty {τ c d : ℕ} (h : cls τ c d = 0) (X0 X1 Y0 Y1 : ℝ) :
    LBval τ c d X0 X1 Y0 Y1 = 0 := by
  simp [LBval, crossQ, constQ, lcQ, ecQ, ldQ, edQ, h]

lemma LBval_full {τ c d : ℕ} (h : cls τ c d = 1) (X0 X1 Y0 Y1 : ℝ) :
    LBval τ c d X0 X1 Y0 Y1
      = (fullQ c d : ℝ) * ((X0 + @W@ * X1) * (if τ = 0 then Y0 + @W@ * Y1 else Y0)) := by
  simp [LBval, crossQ, constQ, lcQ, ecQ, ldQ, edQ, h]

/-- the weighted A-part of one cell pair: A(u₀c + w u₁c, u₀d + w u₁d) -/
def SAf (g0 g1 : ℝ → ℝ) (c d : ℕ) : ℝ :=
  A @A@ (ucell g0 g1 0 c) (ucell g0 g1 0 d) + @W@ * A @A@ (ucell g0 g1 0 c) (ucell g0 g1 1 d)
    + @W@ * A @A@ (ucell g0 g1 1 c) (ucell g0 g1 0 d) + @W@ ^ 2 * A @A@ (ucell g0 g1 1 c) (ucell g0 g1 1 d)

/-- the weighted B-part of one cell pair: B(u₀c + w u₁c, u₀d) -/
def SBf (g0 g1 : ℝ → ℝ) (c d : ℕ) : ℝ :=
  B @A@ (ucell g0 g1 0 c) (ucell g0 g1 0 d) + @W@ * B @A@ (ucell g0 g1 1 c) (ucell g0 g1 0 d)

theorem SA_ge (hg : Adm g0 g1) {c d : ℕ} (hc : c < @M@) (hd : d < @M@) :
    LBval 0 c d (mN g0 g1 0 c) (mN g0 g1 1 c) (mN g0 g1 0 d) (mN g0 g1 1 d) ≤ SAf g0 g1 c d := by
  unfold SAf
  rcases cls_cases 0 c d with h | h | h
  · rw [LBval_empty h, A_empty 0 0 h, A_empty 0 1 h, A_empty 1 0 h, A_empty 1 1 h]; norm_num
  · rw [LBval_full h, A_full 0 0 hc hd h, A_full 0 1 hc hd h, A_full 1 0 hc hd h,
      A_full 1 1 hc hd h]
    apply le_of_eq
    simp only [fullQ, ite_true]; push_cast; ring
  · exact pair_xy hg hc hd h

theorem SB_ge (hg : Adm g0 g1) {τ : ℕ} (hτ : τ ≠ 0) (hτ3 : τ < 3) {c d : ℕ} (hc : c < @M@)
    (hd : d < @M@) :
    LBval τ c d (mN g0 g1 0 c) (mN g0 g1 1 c) (mN g0 g1 0 d) (mN g0 g1 1 d) ≤ SBf g0 g1 c d := by
  unfold SBf
  rcases cls_cases τ c d with h | h | h
  · rw [LBval_empty h, B_empty hτ 0 0 hd h, B_empty hτ 1 0 hd h]; norm_num
  · rw [LBval_full h, B_full hτ 0 0 hc hd h, B_full hτ 1 0 hc hd h]
    apply le_of_eq
    simp only [fullQ, hτ, ite_false]; push_cast; ring
  · exact pair_xz hg hτ hτ3 hc hd h

/-! ## Decomposition of F into cell pairs -/

lemma good_fsum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, Good (f i)) :
    Good (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_const 0
  | insert a s ha ih =>
    have e : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [e]; exact (hf a).add ih

lemma A_sum_left {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, Good (f i)) {V : ℝ → ℝ}
    (hV : Good V) : A @A@ (fun x => ∑ i ∈ s, f i x) V = ∑ i ∈ s, A @A@ (f i) V := by
  unfold A
  rw [← integral_finsetSum s (fun i _ => integrableOn_A (hf i) hV)]
  congr 1; ext p
  rw [Finset.sum_mul, Finset.mul_sum]

lemma A_sum_right {ι : Type*} (s : Finset ι) {U : ℝ → ℝ} (hU : Good U) {f : ι → ℝ → ℝ}
    (hf : ∀ i, Good (f i)) : A @A@ U (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, A @A@ U (f i) := by
  unfold A
  rw [← integral_finsetSum s (fun i _ => integrableOn_A hU (hf i))]
  congr 1; ext p
  rw [Finset.mul_sum, Finset.mul_sum]

lemma B_sum_left {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, Good (f i)) {V : ℝ → ℝ}
    (hV : Good V) : B @A@ (fun x => ∑ i ∈ s, f i x) V = ∑ i ∈ s, B @A@ (f i) V := by
  unfold B
  rw [← integral_finsetSum s (fun i _ => integrableOn_B (hf i) hV)]
  congr 1; ext p
  rw [Finset.sum_mul, Finset.mul_sum]

lemma B_sum_right {ι : Type*} (s : Finset ι) {U : ℝ → ℝ} (hU : Good U) {f : ι → ℝ → ℝ}
    (hf : ∀ i, Good (f i)) : B @A@ U (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, B @A@ U (f i) := by
  unfold B
  rw [← integral_finsetSum s (fun i _ => integrableOn_B hU (hf i))]
  congr 1; ext p
  rw [Finset.mul_sum, Finset.mul_sum]

lemma gcol_eq_on {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (r : ℕ) :
    gcol g0 g1 r x = (if r = 0 then g0 else g1) x := by
  simp only [gcol, indicator_of_mem hx]

/-- F only sees g0 on [0,1] and g1 on [0,1/a] -/
lemma F_gcol : F @A@ g0 g1 = F @A@ (gcol g0 g1 0) (gcol g0 g1 1) := by
  have hG : ∀ x ∈ Icc (0:ℝ) (1/@A@), Gc @A@ g0 g1 x = Gc @A@ (gcol g0 g1 0) (gcol g0 g1 1) x := by
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    unfold Gc; rw [gcol_eq_on hx' 0, gcol_eq_on hx' 1]; simp
  have hA : A @A@ (Gc @A@ g0 g1) (Gc @A@ g0 g1)
      = A @A@ (Gc @A@ (gcol g0 g1 0) (gcol g0 g1 1)) (Gc @A@ (gcol g0 g1 0) (gcol g0 g1 1)) := by
    unfold A
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (fun p hp => ?_)
    simp only [SA, mem_prod] at hp
    rw [hG _ hp.1, hG _ hp.2]
  have hB : B @A@ (Gc @A@ g0 g1) g0 = B @A@ (Gc @A@ (gcol g0 g1 0) (gcol g0 g1 1)) (gcol g0 g1 0) := by
    unfold B
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (fun p hp => ?_)
    simp only [SB, mem_prod] at hp
    rw [hG _ hp.1, gcol_eq_on hp.2 0]; simp
  unfold F; rw [hA, hB]

theorem F_decomp (hg : Adm g0 g1) :
    F @A@ g0 g1 = 1/@TT@ + 1/@AA@ * ∑ c ∈ range @M@, ∑ d ∈ range @M@, (SAf g0 g1 c d + 2 * SBf g0 g1 c d) := by
  rw [F_gcol]
  unfold F
  set hcf : ℕ → ℝ → ℝ := fun c x => 1 * ucell g0 g1 0 c x + ((@A@:ℝ) - 1) * ucell g0 g1 1 c x with hhcf
  have ghc : ∀ c, Good (hcf c) := fun c =>
    ((good_ucell hg 0 c).const_mul 1).add ((good_ucell hg 1 c).const_mul _)
  have hG : Gc @A@ (gcol g0 g1 0) (gcol g0 g1 1) = fun x => ∑ c ∈ range @M@, hcf c x := by
    ext x; unfold Gc
    rw [gcol_eq_sum 0 x, gcol_eq_sum 1 x, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hhcf]; ring
  have h0 : gcol g0 g1 0 = fun x => ∑ d ∈ range @M@, ucell g0 g1 0 d x := funext (gcol_eq_sum 0)
  have gS : Good (fun x => ∑ c ∈ range @M@, hcf c x) := good_fsum _ ghc
  rw [hG, h0, A_sum_left _ ghc gS, B_sum_left _ ghc (good_fsum _ (fun d => good_ucell hg 0 d))]
  have eA : ∀ c, A @A@ (hcf c) (fun x => ∑ c ∈ range @M@, hcf c x) = ∑ d ∈ range @M@, SAf g0 g1 c d := by
    intro c
    rw [A_sum_right _ (ghc c) ghc]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [hhcf]
    simp only []
    rw [A_lin_left (good_ucell hg 0 c) (good_ucell hg 1 c) (ghc d),
      A_lin_right (good_ucell hg 0 c) (good_ucell hg 0 d) (good_ucell hg 1 d),
      A_lin_right (good_ucell hg 1 c) (good_ucell hg 0 d) (good_ucell hg 1 d)]
    unfold SAf; ring
  have eB : ∀ c, B @A@ (hcf c) (fun x => ∑ d ∈ range @M@, ucell g0 g1 0 d x)
      = ∑ d ∈ range @M@, SBf g0 g1 c d := by
    intro c
    rw [B_sum_right _ (ghc c) (fun d => good_ucell hg 0 d)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [hhcf]
    simp only []
    rw [B_lin_left (good_ucell hg 0 c) (good_ucell hg 1 c) (good_ucell hg 0 d)]
    unfold SBf; ring
  rw [Finset.sum_congr rfl (fun c _ => eA c), Finset.sum_congr rfl (fun c _ => eB c)]
  have hs : ∑ c ∈ range @M@, ∑ d ∈ range @M@, SAf g0 g1 c d
      + 2 * ∑ c ∈ range @M@, ∑ d ∈ range @M@, SBf g0 g1 c d
      = ∑ c ∈ range @M@, ∑ d ∈ range @M@, (SAf g0 g1 c d + 2 * SBf g0 g1 c d) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hs]; norm_num

end Axay34.@NS@.Cl
