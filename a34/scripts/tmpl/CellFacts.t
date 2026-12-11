/-
  Axay34.CellFacts@A@ — the per-pair facts (a = @A@, ported; AI Assistant) used by the cell inequality (stage 3):
  decompositions, B1 / cross / bathtub bounds for the A- and B-kernels, the classification of a
  cell pair (full / empty / cut) and the exact values of full and empty pairs.
-/
import Axay34.CellPair@A@
import Axay34.CellAlg

open MeasureTheory Set Axay34.Cell

noncomputable section

namespace Axay34.@NS@.Cl

variable {g0 g1 : ℝ → ℝ}

/-! ## Decompositions -/

lemma A_decomp (hg : Adm g0 g1) (r q c d : ℕ) :
    A @A@ (ucell g0 g1 r c) (ucell g0 g1 q d)
      = mN g0 g1 r c * mN g0 g1 q d * A @A@ (one c) (one d) + mN g0 g1 r c * A @A@ (one c) (dev g0 g1 q d)
        + mN g0 g1 q d * A @A@ (dev g0 g1 r c) (one d) + A @A@ (dev g0 g1 r c) (dev g0 g1 q d) := by
  have e1 : ucell g0 g1 r c = fun x => mN g0 g1 r c * one c x + 1 * dev g0 g1 r c x :=
    funext (ucell_split r c)
  have e2 : ucell g0 g1 q d = fun x => mN g0 g1 q d * one d x + 1 * dev g0 g1 q d x :=
    funext (ucell_split q d)
  have gV : Good (fun x => mN g0 g1 q d * one d x + 1 * dev g0 g1 q d x) :=
    ((good_one d).const_mul _).add ((good_dev hg q d).const_mul 1)
  rw [e1, e2, A_lin_left (good_one c) (good_dev hg r c) gV,
    A_lin_right (good_one c) (good_one d) (good_dev hg q d),
    A_lin_right (good_dev hg r c) (good_one d) (good_dev hg q d)]
  ring

lemma B_decomp (hg : Adm g0 g1) (r q c d : ℕ) :
    B @A@ (ucell g0 g1 r c) (ucell g0 g1 q d)
      = mN g0 g1 r c * mN g0 g1 q d * B @A@ (one c) (one d) + mN g0 g1 r c * B @A@ (one c) (dev g0 g1 q d)
        + mN g0 g1 q d * B @A@ (dev g0 g1 r c) (one d) + B @A@ (dev g0 g1 r c) (dev g0 g1 q d) := by
  have e1 : ucell g0 g1 r c = fun x => mN g0 g1 r c * one c x + 1 * dev g0 g1 r c x :=
    funext (ucell_split r c)
  have e2 : ucell g0 g1 q d = fun x => mN g0 g1 q d * one d x + 1 * dev g0 g1 q d x :=
    funext (ucell_split q d)
  have gV : Good (fun x => mN g0 g1 q d * one d x + 1 * dev g0 g1 q d x) :=
    ((good_one d).const_mul _).add ((good_dev hg q d).const_mul 1)
  rw [e1, e2, B_lin_left (good_one c) (good_dev hg r c) gV,
    B_lin_right (good_one c) (good_one d) (good_dev hg q d),
    B_lin_right (good_dev hg r c) (good_one d) (good_dev hg q d)]
  ring

/-! ## B1 and cross bounds for the two kernels -/

lemma lenR (c : ℕ) : ((lenQ c : ℚ) : ℝ) = PR (c+1) - PR c := by unfold lenQ PR; push_cast; ring

lemma A_B1a (hg : Adm g0 g1) (r q c d : ℕ) :
    -A @A@ (one c) (one d) ≤ A @A@ (ucell g0 g1 r c) (ucell g0 g1 q d) :=
  Jk_B1a (measurable_kA @A@) kA_nonneg kA_le_one (good_ucell hg r c) (good_ucell hg q d) (good_one c)
    (good_one d) (pair_nonneg hg r q c d) _ _ _ _

lemma B_B1a (hg : Adm g0 g1) (r q c d : ℕ) :
    -B @A@ (one c) (one d) ≤ B @A@ (ucell g0 g1 r c) (ucell g0 g1 q d) :=
  Jk_B1a (measurable_kB @A@) kB_nonneg kB_le_one (good_ucell hg r c) (good_ucell hg q d) (good_one c)
    (good_one d) (pair_nonneg hg r q c d) _ _ _ _

lemma A_B1b (hg : Adm g0 g1) (r q : ℕ) {c d : ℕ} (hc : c < @M@) (hd : d < @M@)
    (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@)) (hds : cellS d ⊆ Icc (0:ℝ) (1/@A@)) :
    (lenQ c : ℝ) * (lenQ d : ℝ) * mN g0 g1 r c * mN g0 g1 q d
        - ((lenQ c : ℝ) * (lenQ d : ℝ) - A @A@ (one c) (one d))
      ≤ A @A@ (ucell g0 g1 r c) (ucell g0 g1 q d) := by
  have h := Jk_B1b (measurable_kA @A@) kA_nonneg kA_le_one (good_ucell hg r c) (good_ucell hg q d)
    (good_one c) (good_one d) (pair_le hg r q c d) 0 (1/@A@) 0 (1/@A@)
  rw [int_ucell r hc measurableSet_Icc hcs, int_ucell q hd measurableSet_Icc hds,
    int_one hc measurableSet_Icc hcs, int_one hd measurableSet_Icc hds] at h
  rw [lenR, lenR, A_Jk, A_Jk]
  linarith

lemma B_B1b (hg : Adm g0 g1) (r q : ℕ) {c d : ℕ} (hc : c < @M@) (hd : d < @M@)
    (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@)) (hds : cellS d ⊆ Icc (0:ℝ) 1) :
    (lenQ c : ℝ) * (lenQ d : ℝ) * mN g0 g1 r c * mN g0 g1 q d
        - ((lenQ c : ℝ) * (lenQ d : ℝ) - B @A@ (one c) (one d))
      ≤ B @A@ (ucell g0 g1 r c) (ucell g0 g1 q d) := by
  have h := Jk_B1b (measurable_kB @A@) kB_nonneg kB_le_one (good_ucell hg r c) (good_ucell hg q d)
    (good_one c) (good_one d) (pair_le hg r q c d) 0 (1/@A@) 0 1
  rw [int_ucell r hc measurableSet_Icc hcs, int_ucell q hd measurableSet_Icc hds,
    int_one hc measurableSet_Icc hcs, int_one hd measurableSet_Icc hds] at h
  rw [lenR, lenR, B_Jk, B_Jk]
  linarith

lemma cross_mul {I1 I2 B1 B2 : ℝ} (h1 : I1 ≤ B1) (h2 : I2 ≤ B2) (p1 : 0 ≤ I1) (p2 : 0 ≤ I2) :
    1/2 * (I1 * I2) ≤ 1/2 * (B1 * B2) := by
  have := mul_le_mul h1 h2 p2 (p1.trans h1)
  linarith

lemma A_cross_dev (hg : Adm g0 g1) (r q : ℕ) {c d : ℕ} (hc : c < @M@) (hd : d < @M@)
    (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@)) (hds : cellS d ⊆ Icc (0:ℝ) (1/@A@)) :
    |A @A@ (dev g0 g1 r c) (dev g0 g1 q d)|
      ≤ 1/2 * (((lenQ c : ℝ) * (1 - mN g0 g1 r c ^ 2)) * ((lenQ d : ℝ) * (1 - mN g0 g1 q d ^ 2))) := by
  have h := Jk_cross (measurable_kA @A@) kA_nonneg kA_le_one (good_dev hg r c) (good_dev hg q d)
    0 (1/@A@) 0 (1/@A@) (int_dev hg q hd measurableSet_Icc hds)
  rw [lenR, lenR, A_Jk]
  exact h.trans (cross_mul (l1_dev hg r hc hcs) (l1_dev hg q hd hds) (l1_dev_nonneg r c _)
    (l1_dev_nonneg q d _))

lemma B_cross_dev (hg : Adm g0 g1) (r q : ℕ) {c d : ℕ} (hc : c < @M@) (hd : d < @M@)
    (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@)) (hds : cellS d ⊆ Icc (0:ℝ) 1) :
    |B @A@ (dev g0 g1 r c) (dev g0 g1 q d)|
      ≤ 1/2 * (((lenQ c : ℝ) * (1 - mN g0 g1 r c ^ 2)) * ((lenQ d : ℝ) * (1 - mN g0 g1 q d ^ 2))) := by
  have h := Jk_cross (measurable_kB @A@) kB_nonneg kB_le_one (good_dev hg r c) (good_dev hg q d)
    0 (1/@A@) 0 1 (int_dev hg q hd measurableSet_Icc hds)
  rw [lenR, lenR, B_Jk]
  exact h.trans (cross_mul (l1_dev hg r hc hcs) (l1_dev hg q hd hds) (l1_dev_nonneg r c _)
    (l1_dev_nonneg q d _))

/-! ## The bathtub bound on one cell, from the kernel-checked constant -/

lemma bathtub_cell (hg : Adm g0 g1) (r : ℕ) {c : ℕ} (hc : c < @M@) {α β H g : ℚ} (hβ : 0 < β)
    (hH : 0 ≤ H) (hchk : checkV (α - β * Pq c) (α - H - β * Pq c) (β * lenQ c) g = true)
    {αr βr Hr : ℝ} (hα : ((α : ℚ) : ℝ) = αr) (hβr : ((β : ℚ) : ℝ) = βr) (hHr : ((H : ℚ) : ℝ) = Hr) :
    |∫ s in PR c..PR (c+1), (gcol g0 g1 r s - mN g0 g1 r c) * clampF αr βr Hr s|
      ≤ (g : ℝ) * (lenQ c : ℝ) * (1 - mN g0 g1 r c ^ 2) := by
  subst hα hβr hHr
  have hlt := PR_lt hc
  have hlq : 0 < lenQ c := by unfold lenQ; linarith [gmono c hc]
  have h12 : α - H - β * Pq c ≤ α - β * Pq c := by linarith
  have hD : 0 < β * lenQ c := mul_pos hβ hlq
  have hb := bathtub_abs (α := (α : ℝ)) (β := (β : ℝ)) (H := (H : ℝ)) (γ := (g : ℝ))
    (a := PR c) (b := PR (c+1)) (by exact_mod_cast hβ) (by exact_mod_cast hH) hlt
    (fun p hp0 hp1 => by
      have := checkV_sound hchk h12 hD hp0 hp1
      simp only [lenQ] at this
      push_cast at this
      exact this)
    (gcol_meas hg r) (fun x _ => gcol_bd hg r x)
  rw [lenR]
  exact hb

/-! ## Classification of a cell pair -/

lemma cls_cases (τ c d : ℕ) : cls τ c d = 0 ∨ cls τ c d = 1 ∨ cls τ c d = 2 := by
  unfold cls; split_ifs <;> simp

lemma cls0_full {c d : ℕ} (h : cls 0 c d = 1) : Pq (c+1) + Pq (d+1) ≤ 1/@A@ := by
  unfold cls at h; simp only [ite_true] at h
  split_ifs at h with h1 h2 <;> first | assumption | (simp at h)

lemma cls0_empty {c d : ℕ} (h : cls 0 c d = 0) : 1/@A@ ≤ Pq c + Pq d := by
  unfold cls at h; simp only [ite_true] at h
  split_ifs at h with h1 h2 <;> first | assumption | (simp at h)

lemma cls0_cut {c d : ℕ} (h : cls 0 c d = 2) : ¬ (1/@A@ ≤ Pq c + Pq d) := by
  unfold cls at h; simp only [ite_true] at h
  split_ifs at h with h1 h2 <;> first | assumption | (simp at h)

lemma clsB_full {τ c d : ℕ} (hτ : τ ≠ 0) (h : cls τ c d = 1) : @A@ * Pq (c+1) ≤ Pq d := by
  unfold cls at h; rw [if_neg hτ] at h
  split_ifs at h with h1 h2 <;> first | assumption | (simp at h)

lemma clsB_empty {τ c d : ℕ} (hτ : τ ≠ 0) (h : cls τ c d = 0) : Pq (d+1) ≤ @A@ * Pq c := by
  unfold cls at h; rw [if_neg hτ] at h
  split_ifs at h with h1 h2 <;> first | assumption | (simp at h)

lemma clsB_cut {τ c d : ℕ} (hτ : τ ≠ 0) (h : cls τ c d = 2) : ¬ (Pq (d+1) ≤ @A@ * Pq c) := by
  unfold cls at h; rw [if_neg hτ] at h
  split_ifs at h with h1 h2 <;> first | assumption | (simp at h)

lemma Pq_nonneg {k : ℕ} (hk : k < @M1@) : 0 ≤ Pq k := (grange k hk).1
lemma Pq_le_one {k : ℕ} (hk : k < @M1@) : Pq k ≤ 1 := (grange k hk).2

lemma cellS_lo {c : ℕ} {s : ℝ} (hs : s ∈ cellS c) : PR c ≤ s := (cellS_sub c hs).1
lemma cellS_hi {c : ℕ} {s : ℝ} (hs : s ∈ cellS c) : s ≤ PR (c+1) := (cellS_sub c hs).2
lemma cellS_lt {c : ℕ} (hc0 : c ≠ 0) {s : ℝ} (hs : s ∈ cellS c) : PR c < s := by
  unfold cellS at hs; rw [if_neg hc0] at hs; exact hs.1

lemma PR0' : PR 0 = 0 := PR0

lemma qR {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
lemma qR' {a b : ℚ} (h : a < b) : (a : ℝ) < (b : ℝ) := by exact_mod_cast h

/-- the pieces outside their cell vanish -/
lemma ucell_out (r c : ℕ) {x : ℝ} (hx : x ∉ cellS c) : ucell g0 g1 r c x = 0 := by
  unfold ucell; rw [indicator_of_notMem hx]

/-! ## Full and empty pairs -/

lemma A_full (r q : ℕ) {c d : ℕ} (hc : c < @M@) (hd : d < @M@) (h : cls 0 c d = 1) :
    A @A@ (ucell g0 g1 r c) (ucell g0 g1 q d)
      = (lenQ c : ℝ) * (lenQ d : ℝ) * mN g0 g1 r c * mN g0 g1 q d := by
  have hf := cls0_full h
  have hc1 : Pq (c+1) ≤ 1/@A@ := by linarith [Pq_nonneg (k := d+1) (by omega)]
  have hd1 : Pq (d+1) ≤ 1/@A@ := by linarith [Pq_nonneg (k := c+1) (by omega)]
  have hcs := cellS_sub_half hc hc1
  have hds := cellS_sub_half hd hd1
  have hfR : PR (c+1) + PR (d+1) ≤ 1/@A@ := by
    have := qR hf; push_cast at this; exact this
  rw [A_block (P := cellS c) (Q := cellS d) (fun x hx => ucell_out r c hx)
      (fun x hx => ucell_out q d hx) 1 (fun s hs t ht => by
        unfold kA; rw [if_pos]; linarith [cellS_hi hs, cellS_hi ht]),
    int_ucell r hc measurableSet_Icc hcs, int_ucell q hd measurableSet_Icc hds, lenR, lenR]
  ring

lemma A_empty (r q : ℕ) {c d : ℕ} (h : cls 0 c d = 0) :
    A @A@ (ucell g0 g1 r c) (ucell g0 g1 q d) = 0 := by
  have he := cls0_empty h
  have heR : (1/@A@ : ℝ) ≤ PR c + PR d := by
    have := qR he; push_cast at this; exact this
  rw [A_block (P := cellS c) (Q := cellS d) (fun x hx => ucell_out r c hx)
      (fun x hx => ucell_out q d hx) 0 (fun s hs t ht => ?_)]
  · ring
  unfold kA; rw [if_neg]; push_neg
  rcases Nat.eq_zero_or_pos c with h0 | hpos
  · subst h0
    have hd0 : d ≠ 0 := by
      rintro rfl; rw [gP0] at he; norm_num at he
    have := cellS_lt hd0 ht
    have := cellS_lo hs
    rw [PR0] at heR this; linarith
  · have := cellS_lt (Nat.pos_iff_ne_zero.mp hpos) hs
    have := cellS_lo ht
    linarith

lemma B_full {τ : ℕ} (hτ : τ ≠ 0) (r q : ℕ) {c d : ℕ} (hc : c < @M@) (hd : d < @M@)
    (h : cls τ c d = 1) :
    B @A@ (ucell g0 g1 r c) (ucell g0 g1 q d)
      = (lenQ c : ℝ) * (lenQ d : ℝ) * mN g0 g1 r c * mN g0 g1 q d := by
  have hf := clsB_full hτ h
  have hc1 : Pq (c+1) ≤ 1/@A@ := by linarith [Pq_le_one (k := d) (by omega)]
  have hcs := cellS_sub_half hc hc1
  have hds := cellS_sub01 hd
  have hfR : @A@ * PR (c+1) ≤ PR d := by
    have := qR hf; push_cast at this; exact this
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [gP0] at hf
    have := gmono c hc; have := Pq_nonneg (k := c) (by omega); linarith
  rw [B_block (P := cellS c) (Q := cellS d) (fun x hx => ucell_out r c hx)
      (fun x hx => ucell_out q d hx) 1 (fun s hs t ht => by
        unfold kB; rw [if_pos]; linarith [cellS_hi hs, cellS_lt hd0 ht]),
    int_ucell r hc measurableSet_Icc hcs, int_ucell q hd measurableSet_Icc hds, lenR, lenR]
  ring

lemma B_empty {τ : ℕ} (hτ : τ ≠ 0) (r q : ℕ) {c d : ℕ} (hd : d < @M@) (h : cls τ c d = 0) :
    B @A@ (ucell g0 g1 r c) (ucell g0 g1 q d) = 0 := by
  have he := clsB_empty hτ h
  have heR : PR (d+1) ≤ @A@ * PR c := by
    have := qR he; push_cast at this; exact this
  rw [B_block (P := cellS c) (Q := cellS d) (fun x hx => ucell_out r c hx)
      (fun x hx => ucell_out q d hx) 0 (fun s hs t ht => ?_)]
  · ring
  unfold kB; rw [if_neg]; push_neg
  rcases Nat.eq_zero_or_pos c with h0 | hpos
  · subst h0
    rw [gP0] at he
    have := gmono d hd; have := Pq_nonneg (k := d) (by omega)
    linarith
  · have := cellS_lt (Nat.pos_iff_ne_zero.mp hpos) hs
    have := cellS_hi ht
    linarith

end Axay34.@NS@.Cl
