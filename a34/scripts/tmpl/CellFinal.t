/-
  Axay34.CellFinal@A@ — the cell inequality for a = @A@: the per-pair lower bounds are summed, and
  the sum is exactly T + C + xᵀQx with the far-region certificate's Q and C (kernel-checked in
  Axay34.CellCheck@A@).  Ported from the a = 2 formalization; written with AI Assistant.
-/
import Axay34.CellSum@A@
import Axay34.CellLin@A@
import Axay34.RealCore

open MeasureTheory Set Finset Axay34.Cell

noncomputable section

namespace Axay34.@NS@.Cl

/-! ## Reordering finite sums -/

lemma sum3_comm {A B T : Finset ℕ} (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ c ∈ A, ∑ d ∈ B, ∑ τ ∈ T, f c d τ = ∑ τ ∈ T, ∑ c ∈ A, ∑ d ∈ B, f c d τ := by
  calc ∑ c ∈ A, ∑ d ∈ B, ∑ τ ∈ T, f c d τ = ∑ c ∈ A, ∑ τ ∈ T, ∑ d ∈ B, f c d τ :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

lemma swap_out {A K L : Finset ℕ} (g : ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ A, ∑ k ∈ K, ∑ l ∈ L, g a k l = ∑ k ∈ K, ∑ l ∈ L, ∑ a ∈ A, g a k l := by
  calc ∑ a ∈ A, ∑ k ∈ K, ∑ l ∈ L, g a k l = ∑ k ∈ K, ∑ a ∈ A, ∑ l ∈ L, g a k l := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun k _ => Finset.sum_comm)

lemma sum_range3 (f : ℕ → ℝ) : ∑ τ ∈ range 3, f τ = f 0 + f 1 + f 2 := by
  simp [Finset.sum_range_succ]

/-! ## The sum of all per-pair lower bounds -/

theorem LB_total (x : ℕ → ℝ) :
    ∑ c ∈ range @M@, ∑ d ∈ range @M@,
        (LBval 0 c d (x c) (x (@M@ + c)) (x d) (x (@M@ + d))
          + LBval 1 c d (x c) (x (@M@ + c)) (x d) (x (@M@ + d))
          + LBval 2 c d (x c) (x (@M@ + c)) (x d) (x (@M@ + d)))
      = @AA@ * (Csp : ℝ) + @AA@ * ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, (Qsp k l : ℝ) * x k * x l := by
  have h1 : ∀ c ∈ range @M@, ∀ d ∈ range @M@,
      LBval 0 c d (x c) (x (@M@ + c)) (x d) (x (@M@ + d))
          + LBval 1 c d (x c) (x (@M@ + c)) (x d) (x (@M@ + d))
          + LBval 2 c d (x c) (x (@M@ + c)) (x d) (x (@M@ + d))
        = ∑ τ ∈ range 3, ((constPart τ c d : ℝ)
            + ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, (Mpair τ c d k l : ℝ) * x k * x l) := by
    intro c hc d hd
    rw [sum_range3]
    rw [LB_matrix 0 (mem_range.mp hc) (mem_range.mp hd), LB_matrix 1 (mem_range.mp hc) (mem_range.mp hd),
      LB_matrix 2 (mem_range.mp hc) (mem_range.mp hd)]
  rw [Finset.sum_congr rfl (fun c hc => Finset.sum_congr rfl (fun d hd => h1 c hc d hd))]
  simp only [Finset.sum_add_distrib]
  rw [sum3_comm (fun c d τ => (constPart τ c d : ℝ)),
    sum3_comm (fun c d τ => ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, (Mpair τ c d k l : ℝ) * x k * x l)]
  -- constant part
  have hC : ∑ τ ∈ range 3, ∑ c ∈ range @M@, ∑ d ∈ range @M@, (constPart τ c d : ℝ) = @AA@ * (Csp : ℝ) := by
    unfold Csp; push_cast; ring
  -- quadratic part: move the (k, l) sums outward
  have hQ : ∑ τ ∈ range 3, ∑ c ∈ range @M@, ∑ d ∈ range @M@,
        ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, (Mpair τ c d k l : ℝ) * x k * x l
      = ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, ∑ τ ∈ range 3, ∑ c ∈ range @M@, ∑ d ∈ range @M@,
          (Mpair τ c d k l : ℝ) * x k * x l := by
    rw [Finset.sum_congr rfl (fun τ _ => Finset.sum_congr rfl (fun c _ =>
      swap_out (A := range @M@) (K := range @M2@) (L := range @M2@)
        (fun d k l => (Mpair τ c d k l : ℝ) * x k * x l)))]
    rw [Finset.sum_congr rfl (fun τ _ =>
      swap_out (A := range @M@) (K := range @M2@) (L := range @M2@)
        (fun c k l => ∑ d ∈ range @M@, (Mpair τ c d k l : ℝ) * x k * x l))]
    exact swap_out (A := range 3) (K := range @M2@) (L := range @M2@)
      (fun τ k l => ∑ c ∈ range @M@, ∑ d ∈ range @M@, (Mpair τ c d k l : ℝ) * x k * x l)
  have hM : ∀ k l, ∑ τ ∈ range 3, ∑ c ∈ range @M@, ∑ d ∈ range @M@, (Mpair τ c d k l : ℝ) * x k * x l
      = @AA@ * ((Qsp k l : ℝ) * x k * x l) := by
    intro k l
    have : ∑ τ ∈ range 3, ∑ c ∈ range @M@, ∑ d ∈ range @M@, (Mpair τ c d k l : ℝ) * x k * x l
        = ((∑ τ ∈ range 3, ∑ c ∈ range @M@, ∑ d ∈ range @M@, Mpair τ c d k l : ℚ) : ℝ) * x k * x l := by
      push_cast
      simp only [Finset.sum_mul]
    rw [this, Mpair_total]; push_cast; ring
  rw [hC, hQ]
  simp only [hM, ← Finset.mul_sum]

/-! ## Symmetrisation and the certificate's quadratic form -/

theorem Qsp_qf (x : ℕ → ℝ) :
    ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, (Qsp k l : ℝ) * x k * x l
      = ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, (QmN k l : ℝ) * x k * x l := by
  have hswap : ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, (Qsp k l : ℝ) * x k * x l
      = ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, (Qsp l k : ℝ) * x k * x l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
  have hsum : ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, ((Qsp k l : ℝ) + (Qsp l k : ℝ)) * x k * x l
      = ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, 2 * ((QmN k l : ℝ) * x k * x l) := by
    refine Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun l hl => ?_))
    have := Qsp_sym (mem_range.mp hk) (mem_range.mp hl)
    have h' : (Qsp k l : ℝ) + (Qsp l k : ℝ) = 2 * (QmN k l : ℝ) := by exact_mod_cast this
    rw [h']; ring
  have hsplit : ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, ((Qsp k l : ℝ) + (Qsp l k : ℝ)) * x k * x l
      = ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, (Qsp k l : ℝ) * x k * x l
        + ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, (Qsp l k : ℝ) * x k * x l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  simp only [← Finset.mul_sum] at hsum
  linarith

theorem QmN_out : ∀ k < @M2@, ∀ l < @M2@, ¬ (k < @NA@ ∧ l < @NA@) → QmN k l = 0 := by
  decide +kernel

lemma sum_restrict (f : ℕ → ℕ → ℝ)
    (h : ∀ k < @M2@, ∀ l < @M2@, ¬ (k < @NA@ ∧ l < @NA@) → f k l = 0) :
    ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, f k l = ∑ k ∈ range @NA@, ∑ l ∈ range @NA@, f k l := by
  have hs : range @NA@ ⊆ range @M2@ := Finset.range_mono (by norm_num)
  calc ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, f k l = ∑ k ∈ range @M2@, ∑ l ∈ range @NA@, f k l :=
        Finset.sum_congr rfl (fun k hk => (Finset.sum_subset hs (fun l hl hl' =>
          h k (mem_range.mp hk) l (mem_range.mp hl)
            (fun hh => hl' (mem_range.mpr hh.2)))).symm)
    _ = ∑ k ∈ range @NA@, ∑ l ∈ range @NA@, f k l :=
        (Finset.sum_subset hs (fun k hk hk' => Finset.sum_eq_zero (fun l hl =>
          h k (mem_range.mp hk) l (by have := mem_range.mp hl; omega)
            (fun hh => hk' (mem_range.mpr hh.1))))).symm

theorem qfX_eq (x : ℕ → ℝ) :
    qfX (fun i j => (@F@.D.Qm i j : ℝ)) (fun i : Fin @NA@ => x i.val)
      = ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, (QmN k l : ℝ) * x k * x l := by
  rw [sum_restrict (fun k l => (QmN k l : ℝ) * x k * x l) (fun k hk l hl h => by
    beta_reduce; rw [QmN_out k hk l hl h]; simp)]
  unfold qfX
  show ∑ i : Fin @NA@, ∑ j : Fin @NA@, (QmN i.val j.val : ℝ) * x i.val * x j.val = _
  calc ∑ i : Fin @NA@, ∑ j : Fin @NA@, (QmN i.val j.val : ℝ) * x i.val * x j.val
      = ∑ i : Fin @NA@, ∑ l ∈ range @NA@, (QmN i.val l : ℝ) * x i.val * x l := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact Fin.sum_univ_eq_sum_range (fun l => (QmN i.val l : ℝ) * x i.val * x l) @NA@
    _ = ∑ k ∈ range @NA@, ∑ l ∈ range @NA@, (QmN k l : ℝ) * x k * x l :=
        Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ range @NA@, (QmN k l : ℝ) * x k * x l) @NA@

/-! ## Means -/

variable {g0 g1 : ℝ → ℝ}

lemma int_gcol_Icc (hg : Adm g0 g1) (r : ℕ) {c : ℕ} (hc : c < @M@) :
    ∫ x in PR c..PR (c+1), gcol g0 g1 r x
      = ∫ x in Icc (PR c) (PR (c+1)), (if r = 0 then g0 else g1) x := by
  rw [intervalIntegral.integral_of_le (PR_lt hc).le, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨(PR_range (k := c) (by omega)).1.trans hx.1,
    hx.2.trans (PR_range (k := c + 1) (by omega)).2⟩
  simp only [gcol, indicator_of_mem hx']

lemma mN_xN0 (hg : Adm g0 g1) {c : ℕ} (hc : c < @M@) : mN g0 g1 0 c = xN g0 g1 c := by
  unfold mN xN cm
  rw [if_pos hc, int_gcol_Icc hg 0 hc]
  simp

lemma mN_xN1 (hg : Adm g0 g1) {c : ℕ} (hc : c < @M@) : mN g0 g1 1 c = xN g0 g1 (@M@ + c) := by
  unfold mN xN cm
  rw [if_neg (by omega), int_gcol_Icc hg 1 hc, Nat.add_sub_cancel_left]
  simp


end Axay34.@NS@.Cl

namespace Axay34.@NS@

open Cl

/-- THE CELL INEQUALITY (a = @A@): for every relaxed colouring, F is bounded below by the
far-region certificate's quadratic form at the @NA@ cell means. -/
theorem cell_ineq {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) :
    (@F@.Tc : ℝ) + @F@.Cc + qfX (fun i j => (@F@.D.Qm i j : ℝ)) (xact g0 g1) ≤ F @A@ g0 g1 := by
  rw [F_decomp hg]
  set x : ℕ → ℝ := xN g0 g1 with hx
  have hlow : ∑ c ∈ range @M@, ∑ d ∈ range @M@,
        (LBval 0 c d (x c) (x (@M@ + c)) (x d) (x (@M@ + d))
          + LBval 1 c d (x c) (x (@M@ + c)) (x d) (x (@M@ + d))
          + LBval 2 c d (x c) (x (@M@ + c)) (x d) (x (@M@ + d)))
      ≤ ∑ c ∈ range @M@, ∑ d ∈ range @M@, (SAf g0 g1 c d + 2 * SBf g0 g1 c d) := by
    refine Finset.sum_le_sum (fun c hc => Finset.sum_le_sum (fun d hd => ?_))
    have hc' := mem_range.mp hc
    have hd' := mem_range.mp hd
    rw [hx, ← mN_xN0 hg hc', ← mN_xN1 hg hc', ← mN_xN0 hg hd', ← mN_xN1 hg hd']
    have a := SA_ge hg hc' hd'
    have b1 := SB_ge hg (τ := 1) (by norm_num) (by norm_num) hc' hd'
    have b2 := SB_ge hg (τ := 2) (by norm_num) (by norm_num) hc' hd'
    linarith
  rw [LB_total x] at hlow
  have hq := Qsp_qf x
  have hqf := qfX_eq x
  have hxm : xact g0 g1 = fun i : Fin @NA@ => x i.val := rfl
  have hT : ((@F@.Tc : ℚ) : ℝ) = 1/@TT@ := by unfold @F@.Tc; push_cast; ring
  rw [hxm, hqf, ← hq, Csp_eq.symm, hT]
  linarith

end Axay34.@NS@
