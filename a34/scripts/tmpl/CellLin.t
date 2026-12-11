/-
  Axay34.CellLin@A@ — for a = @A@: the @NA@ cell means used by the far-region certificate
  (rows 0..@M@−1: g0 on the cells of [0,1]; rows @M@..@NA@−1: g1 on the cells of [0,1/@A@]),
  their bound, and the linear identity  w·x = ∫ g*·g = (1 + 1/@A@) − dist(g, g*).
  Ported from the a = 2 formalization (Glue); written with AI Assistant.
-/
import Axay34.CellPair@A@
import Axay34.Data@A@

open MeasureTheory Set Finset Axay34.Cell

noncomputable section

namespace Axay34.@NS@.Cl

/-! ## Cell means -/

/-- mean of g over cell c -/
def cm (g : ℝ → ℝ) (c : ℕ) : ℝ := (∫ t in Icc (PR c) (PR (c+1)), g t) / (PR (c+1) - PR c)
/-- the cell means (index k < @M@: g0 on cell k; index @M@ + c: g1 on cell c) -/
def xN (g0 g1 : ℝ → ℝ) (k : ℕ) : ℝ := if k < @M@ then cm g0 k else cm g1 (k - @M@)

lemma cm_bound {g : ℝ → ℝ} (hb : ∀ x, |g x| ≤ 1) {c : ℕ} (hc : c < @M@) : |cm g c| ≤ 1 := by
  have hlt := PR_lt hc
  have hlen : 0 < PR (c+1) - PR c := by linarith
  unfold cm
  rw [abs_div, abs_of_pos hlen, div_le_one hlen]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (PR c) (PR (c+1))) (f := g)
    (C := 1) (by simp) (fun x _ => by rw [Real.norm_eq_abs]; exact hb x)
  rw [Real.norm_eq_abs, Real.volume_real_Icc_of_le hlt.le, one_mul] at this
  exact this

lemma xN_bound {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) {k : ℕ} (hk : k < @M2@) : |xN g0 g1 k| ≤ 1 := by
  unfold xN
  split_ifs with h
  · exact cm_bound hg.b0 h
  · exact cm_bound hg.b1 (by omega)

/-! ## The step profile g* on the grid -/

def s0 (c : ℕ) : ℚ := if @P1@ ≤ Pq c ∧ Pq (c+1) ≤ @P2@ then 1 else -1
def s1 (c : ℕ) : ℚ := if @Q@ ≤ Pq c then 1 else -1
def wn (k : ℕ) : ℚ := ((@F@.D.wz.getD k 0 : ℤ) : ℚ) / @F@.D.Dw

theorem gstr0 : ∀ c < @M@, (@P1@ ≤ Pq c ∧ Pq (c+1) ≤ @P2@) ∨ (Pq (c+1) ≤ @P1@ ∨ @P2@ ≤ Pq c) := by
  decide +kernel
theorem gstr1 : ∀ c < @IA@, @Q@ ≤ Pq c ∨ Pq (c+1) ≤ @Q@ := by decide +kernel
theorem gw0 : ∀ c < @M@, wn c = (Pq (c+1) - Pq c) * s0 c := by decide +kernel
theorem gw1 : ∀ c < @IA@, wn (@M@ + c) = (Pq (c+1) - Pq c) * s1 c := by decide +kernel

lemma gs0_on_cell {c : ℕ} (hc : c < @M@) {x : ℝ} (hx : x ∈ Ioo (PR c) (PR (c+1))) :
    gs0 x = (s0 c : ℝ) := by
  have hm := gmono c hc
  unfold gs0 gst0 I
  rcases gstr0 c hc with ⟨h1, h2⟩ | h
  · have e : s0 c = 1 := by unfold s0; rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨h1, h2⟩ hn)]
    rw [e, Rat.cast_one]
    have a1 : ((@P1@ : ℚ) : ℝ) ≤ PR c := PR_ge h1
    have a2 : PR (c+1) ≤ ((@P2@ : ℚ) : ℝ) := PR_le h2
    push_cast at a1 a2
    rw [indicator_of_mem (show x ∈ Icc (@P1@ : ℝ) (@P2@) from ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
    norm_num
  · have e : s0 c = -1 := by
      unfold s0; rw [ite_eq_right_iff.mpr]; rintro ⟨h1, h2⟩
      rcases h with h | h
      · have : Pq c < @P1@ := lt_of_lt_of_le hm h; linarith
      · have : @P2@ < Pq (c+1) := lt_of_le_of_lt h hm; linarith
    rw [e]; push_cast
    have hn : x ∉ Icc (@P1@ : ℝ) (@P2@) := by
      intro hm'
      rcases h with h | h
      · have a : PR (c+1) ≤ ((@P1@ : ℚ) : ℝ) := PR_le h
        push_cast at a; linarith [hx.2, hm'.1]
      · have a : ((@P2@ : ℚ) : ℝ) ≤ PR c := PR_ge h
        push_cast at a; linarith [hx.1, hm'.2]
    rw [indicator_of_notMem hn]; norm_num

lemma gs1_on_cell {c : ℕ} (hc : c < @IA@) {x : ℝ} (hx : x ∈ Ioo (PR c) (PR (c+1))) :
    gs1 x = (s1 c : ℝ) := by
  have hm := gmono c (by omega)
  have hr := PR_range (k := c + 1) (by omega)
  unfold gs1 gst1 I
  rcases gstr1 c hc with h | h
  · have e : s1 c = 1 := by unfold s1; rw [if_pos h]
    rw [e, Rat.cast_one]
    have a : ((@Q@ : ℚ) : ℝ) ≤ PR c := PR_ge h
    push_cast at a
    rw [indicator_of_mem (show x ∈ Icc (@Q@ : ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2, hr.2]⟩)]
    norm_num
  · have e : s1 c = -1 := by
      unfold s1; rw [if_neg]; intro h1
      have : Pq c < @Q@ := lt_of_lt_of_le hm h; linarith
    rw [e]; push_cast
    have a : PR (c+1) ≤ ((@Q@ : ℚ) : ℝ) := PR_le h
    push_cast at a
    have hn : x ∉ Icc (@Q@ : ℝ) 1 := fun hm' => by linarith [hx.2, hm'.1]
    rw [indicator_of_notMem hn]; norm_num

/-! ## The certificate's linear form is the overlap with g* -/

lemma gs0_pm' (x : ℝ) : gs0 x = 1 ∨ gs0 x = -1 := gst0_pm _ _ x
lemma gs1_pm' (x : ℝ) : gs1 x = 1 ∨ gs1 x = -1 := gst1_pm _ x

lemma prod_bd {s g : ℝ} (hs : s = 1 ∨ s = -1) (hg : |g| ≤ 1) : |s * g| ≤ 1 := by
  rcases hs with h | h <;> simp [h, hg]

/-- |g − s| = 1 − s·g for s = ±1 and |g| ≤ 1 -/
lemma abs_sub_pm {s g : ℝ} (hs : s = 1 ∨ s = -1) (hg : |g| ≤ 1) : s * g = 1 - |g - s| := by
  obtain ⟨g1, g2⟩ := abs_le.mp hg
  rcases hs with h | h <;> subst h
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [show g - -1 = g + 1 by ring, abs_of_nonneg (by linarith)]; ring

lemma cellL0 {g0 : ℝ → ℝ} (hm : Measurable g0) (hb : ∀ x, |g0 x| ≤ 1) {c : ℕ}
    (hc : c < @M@) : (wn c : ℝ) * cm g0 c = ∫ x in PR c..PR (c+1), gs0 x * g0 x := by
  have hlt := PR_lt hc
  have hlen : PR (c+1) - PR c ≠ 0 := (sub_pos.mpr hlt).ne'
  have hw : (wn c : ℝ) = (PR (c+1) - PR c) * (s0 c : ℝ) := by
    unfold PR; rw [gw0 c hc]; push_cast; ring
  rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo]
  have e : ∫ x in Ioo (PR c) (PR (c+1)), gs0 x * g0 x
      = ∫ x in Ioo (PR c) (PR (c+1)), (s0 c : ℝ) * g0 x :=
    setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [gs0_on_cell hc hx])
  rw [e, ← integral_Icc_eq_integral_Ioo, integral_const_mul, hw]
  unfold cm
  field_simp

lemma cellL1 {g1 : ℝ → ℝ} (hm : Measurable g1) (hb : ∀ x, |g1 x| ≤ 1) {c : ℕ}
    (hc : c < @IA@) : (wn (@M@ + c) : ℝ) * cm g1 c = ∫ x in PR c..PR (c+1), gs1 x * g1 x := by
  have hlt := PR_lt (k := c) (by omega)
  have hlen : PR (c+1) - PR c ≠ 0 := (sub_pos.mpr hlt).ne'
  have hw : (wn (@M@ + c) : ℝ) = (PR (c+1) - PR c) * (s1 c : ℝ) := by
    unfold PR; rw [gw1 c hc]; push_cast; ring
  rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo]
  have e : ∫ x in Ioo (PR c) (PR (c+1)), gs1 x * g1 x
      = ∫ x in Ioo (PR c) (PR (c+1)), (s1 c : ℝ) * g1 x :=
    setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [gs1_on_cell hc hx])
  rw [e, ← integral_Icc_eq_integral_Ioo, integral_const_mul, hw]
  unfold cm
  field_simp

lemma good_gs0 : Good gs0 := good_gst0 _ _
lemma good_gs1 : Good gs1 := good_gst1 _

lemma sumL0 {g0 : ℝ → ℝ} (hm : Measurable g0) (hb : ∀ x, |g0 x| ≤ 1) :
    ∑ c ∈ range @M@, (wn c : ℝ) * cm g0 c = ∫ x in Icc (0:ℝ) 1, gs0 x * g0 x := by
  have e : ∑ c ∈ range @M@, (wn c : ℝ) * cm g0 c
      = ∑ c ∈ range @M@, ∫ x in PR c..PR (c+1), gs0 x * g0 x :=
    Finset.sum_congr rfl (fun c hc => cellL0 hm hb (mem_range.mp hc))
  rw [e, intervalIntegral.sum_integral_adjacent_intervals (a := PR) (fun k hk => ?_)]
  · rw [PR0, PRM, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  · have hlt := PR_lt hk
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
    exact intOn_of_bdd (good_gs0.meas.mul hm) (fun x _ => prod_bd (gs0_pm' x) (hb x))

lemma sumL1 {g1 : ℝ → ℝ} (hm : Measurable g1) (hb : ∀ x, |g1 x| ≤ 1) :
    ∑ c ∈ range @IA@, (wn (@M@ + c) : ℝ) * cm g1 c = ∫ x in Icc (0:ℝ) (1/@A@), gs1 x * g1 x := by
  have e : ∑ c ∈ range @IA@, (wn (@M@ + c) : ℝ) * cm g1 c
      = ∑ c ∈ range @IA@, ∫ x in PR c..PR (c+1), gs1 x * g1 x :=
    Finset.sum_congr rfl (fun c hc => cellL1 hm hb (mem_range.mp hc))
  rw [e, intervalIntegral.sum_integral_adjacent_intervals (a := PR) (fun k hk => ?_)]
  · rw [PR0, PRIA, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  · have hlt := PR_lt (k := k) (by omega)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
    exact intOn_of_bdd (good_gs1.meas.mul hm) (fun x _ => prod_bd (gs1_pm' x) (hb x))

lemma overlap {g s : ℝ → ℝ} (hg : Good g) (hs : Good s) (hpm : ∀ x, s x = 1 ∨ s x = -1)
    (hb : ∀ x, |g x| ≤ 1) (L : ℝ) (hL : 0 ≤ L) :
    ∫ x in Icc (0:ℝ) L, s x * g x = L - ∫ x in Icc (0:ℝ) L, |g x - s x| := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun x _ => abs_sub_pm (hpm x) (hb x))]
  have i1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (0:ℝ) L) := goodIntOn (good_const 1) (vol_Icc_ne_top 0 L)
  have i2 : IntegrableOn (fun x => |g x - s x|) (Icc (0:ℝ) L) :=
    goodIntOn ((hg.sub hs).abs') (vol_Icc_ne_top 0 L)
  rw [integral_sub i1 i2, setIntegral_const, Real.volume_real_Icc_of_le hL]
  simp

end Axay34.@NS@.Cl

namespace Axay34.@NS@

open Cl

/-- the @NA@ cell means of (g0, g1) used by the far-region certificate -/
def xact (g0 g1 : ℝ → ℝ) : Fin @NA@ → ℝ := fun i => xN g0 g1 i.val

theorem xact_bound {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) : ∀ i, |xact g0 g1 i| ≤ 1 :=
  fun i => xN_bound hg (by omega)

/-- the certificate's linear form at the cell means is the overlap with g* -/
theorem lin {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) :
    ∑ i, (@F@.D.wv i : ℝ) * xact g0 g1 i = @OMS@ - Axay34.@NS@.dist g0 g1 := by
  have e1 : ∑ i, (@F@.D.wv i : ℝ) * xact g0 g1 i = ∑ k ∈ range @NA@, (wn k : ℝ) * xN g0 g1 k :=
    Fin.sum_univ_eq_sum_range (fun k => (wn k : ℝ) * xN g0 g1 k) @NA@
  have e2 : ∑ k ∈ range @NA@, (wn k : ℝ) * xN g0 g1 k
      = ∑ k ∈ range @M@, (wn k : ℝ) * xN g0 g1 k
        + ∑ k ∈ range @IA@, (wn (@M@ + k) : ℝ) * xN g0 g1 (@M@ + k) :=
    Finset.sum_range_add (fun k => (wn k : ℝ) * xN g0 g1 k) @M@ @IA@
  have e3 : ∑ k ∈ range @M@, (wn k : ℝ) * xN g0 g1 k = ∑ k ∈ range @M@, (wn k : ℝ) * cm g0 k :=
    Finset.sum_congr rfl (fun k hk => by unfold xN; rw [if_pos (mem_range.mp hk)])
  have e4 : ∑ k ∈ range @IA@, (wn (@M@ + k) : ℝ) * xN g0 g1 (@M@ + k)
      = ∑ k ∈ range @IA@, (wn (@M@ + k) : ℝ) * cm g1 k :=
    Finset.sum_congr rfl (fun k _ => by
      unfold xN; rw [if_neg (by omega), Nat.add_sub_cancel_left])
  rw [e1, e2, e3, e4, sumL0 hg.m0 hg.b0, sumL1 hg.m1 hg.b1,
    overlap hg.good0 good_gs0 gs0_pm' hg.b0 1 zero_le_one,
    overlap hg.good1 good_gs1 gs1_pm' hg.b1 (1/@A@) (by norm_num)]
  unfold Axay34.@NS@.dist distA gs0 gs1
  ring

end Axay34.@NS@
