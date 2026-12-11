/-
  Axay34.CellPair@A@ — the analysis of one pair of cells for a = @A@: cells and the partition of
  [0,1], the colour pieces u_{r,c}, the fibre functions of the two kernels, the decomposition
  used by the B3 inequality, and the cross / L¹ / B1 bounds.  Ported from the a = 2
  formalization; written with AI Assistant.
-/
import Axay34.CellCoef@A@
import Axay34.Star

open MeasureTheory Set Axay34.Cell

noncomputable section

namespace Axay34.@NS@.Cl

/-! ## The grid over the reals -/

def PR (k : ℕ) : ℝ := (Pq k : ℝ)

lemma PR_lt {k : ℕ} (hk : k < @M@) : PR k < PR (k+1) := by unfold PR; exact_mod_cast gmono k hk
lemma PR_range {k : ℕ} (hk : k < @M1@) : 0 ≤ PR k ∧ PR k ≤ 1 := by
  unfold PR; obtain ⟨h1, h2⟩ := grange k hk; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
lemma PR_ge {k : ℕ} {a : ℚ} (h : a ≤ Pq k) : (a : ℝ) ≤ PR k := by unfold PR; exact_mod_cast h
lemma PR_le {k : ℕ} {a : ℚ} (h : Pq k ≤ a) : PR k ≤ (a : ℝ) := by unfold PR; exact_mod_cast h
lemma PR0 : PR 0 = 0 := by unfold PR; rw [gP0]; simp
lemma PRIA : PR @IA@ = 1/@A@ := by unfold PR; rw [gPIA]; push_cast; ring
lemma PRM : PR @M@ = 1 := by unfold PR; rw [gPM]; simp

/-! ## Cells -/

def cellS (c : ℕ) : Set ℝ := if c = 0 then Icc (PR 0) (PR 1) else Ioc (PR c) (PR (c+1))

lemma cellS_meas (c : ℕ) : MeasurableSet (cellS c) := by
  unfold cellS; split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

lemma cellS_sub (c : ℕ) : cellS c ⊆ Icc (PR c) (PR (c+1)) := by
  unfold cellS; split_ifs with h
  · subst h; exact subset_rfl
  · exact Ioc_subset_Icc_self

lemma setInt_cellS {c : ℕ} (hc : c < @M@) (f : ℝ → ℝ) :
    ∫ x in cellS c, f x = ∫ x in PR c..PR (c+1), f x := by
  rw [intervalIntegral.integral_of_le (PR_lt hc).le]
  unfold cellS; split_ifs with h
  · subst h; exact integral_Icc_eq_integral_Ioc
  · rfl

def telF (f : ℝ → ℝ) (x : ℝ) (c : ℕ) : ℝ :=
  if c = 0 then (Iio (PR 0)).indicator f x else (Iic (PR c)).indicator f x

lemma cell_tel (f : ℝ → ℝ) (x : ℝ) {c : ℕ} (hc : c < @M@) :
    (cellS c).indicator f x = telF f x (c+1) - telF f x c := by
  have hlt := PR_lt hc
  unfold telF cellS
  rw [if_neg (Nat.succ_ne_zero c)]
  split_ifs with h
  · subst h
    rw [← Iic_sdiff_Iio,
      indicator_sdiff (show Iio (PR 0) ⊆ Iic (PR (0+1)) from fun y hy => le_of_lt (lt_trans hy hlt))]
    rfl
  · rw [← Iic_sdiff_Iic, indicator_sdiff (Iic_subset_Iic.mpr hlt.le)]
    rfl

lemma cell_partition (f : ℝ → ℝ) (x : ℝ) :
    ∑ c ∈ Finset.range @M@, (cellS c).indicator f x = (Icc (0:ℝ) 1).indicator f x := by
  rw [Finset.sum_congr rfl (fun c hc => cell_tel f x (Finset.mem_range.mp hc)), Finset.sum_range_sub]
  unfold telF
  rw [if_neg (by norm_num : (@M@:ℕ) ≠ 0), if_pos rfl, PRM, PR0]
  have e := congrFun (indicator_sdiff (show Iio (0:ℝ) ⊆ Iic 1 from
    fun y (hy : y < 0) => (by linarith : y ≤ 1)) f) x
  rw [Iic_sdiff_Iio] at e
  rw [e]; rfl

/-! ## The colour pieces -/

/-- colour of class r (0 = even, 1 = odd), cut off outside [0,1] -/
def gcol (g0 g1 : ℝ → ℝ) (r : ℕ) : ℝ → ℝ := (Icc (0:ℝ) 1).indicator (if r = 0 then g0 else g1)
/-- its restriction to cell c -/
def ucell (g0 g1 : ℝ → ℝ) (r c : ℕ) : ℝ → ℝ := (cellS c).indicator (gcol g0 g1 r)
/-- mean over cell c -/
def mN (g0 g1 : ℝ → ℝ) (r c : ℕ) : ℝ :=
  (∫ x in PR c..PR (c+1), gcol g0 g1 r x) / (PR (c+1) - PR c)
/-- indicator of cell c, and the deviation from the mean on cell c -/
def one (c : ℕ) : ℝ → ℝ := (cellS c).indicator (fun _ => 1)
def dev (g0 g1 : ℝ → ℝ) (r c : ℕ) : ℝ → ℝ :=
  (cellS c).indicator (fun x => gcol g0 g1 r x - mN g0 g1 r c)

variable {g0 g1 : ℝ → ℝ}

lemma gcol_bd (hg : Adm g0 g1) (r : ℕ) (x : ℝ) : |gcol g0 g1 r x| ≤ 1 := by
  unfold gcol
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem hx]
    split_ifs
    · exact hg.b0 x
    · exact hg.b1 x
  · rw [indicator_of_notMem hx]; simp

lemma gcol_meas (hg : Adm g0 g1) (r : ℕ) : Measurable (gcol g0 g1 r) := by
  unfold gcol
  split_ifs
  · exact hg.m0.indicator measurableSet_Icc
  · exact hg.m1.indicator measurableSet_Icc

lemma good_gcol (hg : Adm g0 g1) (r : ℕ) : Good (gcol g0 g1 r) :=
  ⟨gcol_meas hg r, ⟨1, zero_le_one, gcol_bd hg r⟩⟩

lemma good_ucell (hg : Adm g0 g1) (r c : ℕ) : Good (ucell g0 g1 r c) :=
  (good_gcol hg r).indicator (cellS_meas c)

lemma good_one (c : ℕ) : Good (one c) := (good_const 1).indicator (cellS_meas c)

lemma good_dev (hg : Adm g0 g1) (r c : ℕ) : Good (dev g0 g1 r c) :=
  ((good_gcol hg r).sub (good_const _)).indicator (cellS_meas c)

lemma gcol_eq_sum (r : ℕ) (x : ℝ) : gcol g0 g1 r x = ∑ c ∈ Finset.range @M@, ucell g0 g1 r c x := by
  unfold ucell
  rw [cell_partition, gcol, indicator_indicator, inter_self]

lemma ucell_split (r c : ℕ) (x : ℝ) :
    ucell g0 g1 r c x = mN g0 g1 r c * one c x + 1 * dev g0 g1 r c x := by
  unfold ucell one dev
  by_cases hx : x ∈ cellS c
  · simp only [indicator_of_mem hx]; ring
  · simp only [indicator_of_notMem hx]; ring

lemma mN_bd (hg : Adm g0 g1) (r : ℕ) {c : ℕ} (hc : c < @M@) : |mN g0 g1 r c| ≤ 1 := by
  have hlt := PR_lt hc
  have hℓ : 0 < PR (c+1) - PR c := sub_pos.2 hlt
  unfold mN
  rw [abs_div, abs_of_pos hℓ, div_le_one hℓ]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := PR c) (b := PR (c+1)) (C := 1)
    (f := gcol g0 g1 r) (fun x _ => by rw [Real.norm_eq_abs]; exact gcol_bd hg r x)
  rw [Real.norm_eq_abs, abs_of_pos hℓ, one_mul] at this
  exact this

lemma int_gcol (r : ℕ) {c : ℕ} (hc : c < @M@) :
    ∫ x in PR c..PR (c+1), gcol g0 g1 r x = (PR (c+1) - PR c) * mN g0 g1 r c := by
  have hℓ : PR (c+1) - PR c ≠ 0 := (sub_pos.2 (PR_lt hc)).ne'
  unfold mN; field_simp

/-- integrals of the pieces over a window S that contains the cell -/
lemma int_ucell (r : ℕ) {c : ℕ} (hc : c < @M@) {S : Set ℝ} (hS : MeasurableSet S) (hsub : cellS c ⊆ S) :
    ∫ x in S, ucell g0 g1 r c x = (PR (c+1) - PR c) * mN g0 g1 r c := by
  unfold ucell
  rw [setIntegral_indicator (cellS_meas c), inter_eq_right.mpr hsub, setInt_cellS hc, int_gcol r hc]

lemma int_one {c : ℕ} (hc : c < @M@) {S : Set ℝ} (hS : MeasurableSet S) (hsub : cellS c ⊆ S) :
    ∫ x in S, one c x = PR (c+1) - PR c := by
  unfold one
  rw [setIntegral_indicator (cellS_meas c), inter_eq_right.mpr hsub, setInt_cellS hc,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

lemma int_dev (hg : Adm g0 g1) (r : ℕ) {c : ℕ} (hc : c < @M@) {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : cellS c ⊆ S) : ∫ x in S, dev g0 g1 r c x = 0 := by
  have hlt := PR_lt hc
  unfold dev
  rw [setIntegral_indicator (cellS_meas c), inter_eq_right.mpr hsub, setInt_cellS hc,
    intervalIntegral.integral_sub (iint_of_bdd (gcol_meas hg r) hlt.le (fun x _ => gcol_bd hg r x))
      intervalIntegrable_const,
    int_gcol r hc, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ## Fibre functions of the two kernels -/

lemma vol_Ioc_Iio {a b c : ℝ} (hab : a ≤ b) :
    volume.real (Ioc a b ∩ Iio c) = max (min b c - a) 0 := by
  rcases le_total c a with h1 | h1
  · have e : Ioc a b ∩ Iio c = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_empty_iff_false, iff_false, not_and]
      intro hy1 hy3; linarith [hy1.1]
    rw [e, measureReal_empty, max_eq_right]; linarith [min_le_right b c]
  rcases le_or_gt c b with h2 | h2
  · have e : Ioc a b ∩ Iio c = Ioo a c := by
      ext y
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨⟨h3, _⟩, h5⟩; exact ⟨h3, h5⟩
      · rintro ⟨h3, h5⟩; exact ⟨⟨h3, by linarith⟩, h5⟩
    rw [e, Real.volume_real_Ioo_of_le h1, min_eq_right h2, max_eq_left (by linarith)]
  · have e : Ioc a b ∩ Iio c = Ioc a b := by
      ext y
      simp only [mem_inter_iff, mem_Ioc, mem_Iio]
      constructor
      · rintro ⟨h3, _⟩; exact h3
      · rintro ⟨h3, h4⟩; exact ⟨⟨h3, h4⟩, by linarith⟩
    rw [e, Real.volume_real_Ioc_of_le hab, min_eq_left h2.le, max_eq_left (by linarith)]

lemma kA_ind (s t : ℝ) : kA @A@ (s, t) = (Iic (1/@A@ - s)).indicator (fun _ => (1:ℝ)) t := by
  unfold kA
  by_cases h : s + t ≤ 1/@A@
  · rw [if_pos h, indicator_of_mem (show t ∈ Iic (1/@A@ - s) by simp only [mem_Iic]; linarith)]
  · rw [if_neg h, indicator_of_notMem (show t ∉ Iic (1/@A@ - s) by
      simp only [mem_Iic]; intro h'; exact h (by linarith))]

lemma kB_ind1 (s t : ℝ) : kB @A@ (s, t) = (Ioi (@A@ * s)).indicator (fun _ => (1:ℝ)) t := by
  unfold kB
  by_cases h : @A@ * s < t
  · rw [if_pos h, indicator_of_mem (show t ∈ Ioi (@A@ * s) from h)]
  · rw [if_neg h, indicator_of_notMem (show t ∉ Ioi (@A@ * s) from h)]

lemma kB_ind2 (s t : ℝ) : kB @A@ (s, t) = (Iio (t / @A@)).indicator (fun _ => (1:ℝ)) s := by
  unfold kB
  by_cases h : @A@ * s < t
  · rw [if_pos h, indicator_of_mem (show s ∈ Iio (t / @A@) by simp only [mem_Iio]; linarith)]
  · rw [if_neg h, indicator_of_notMem (show s ∉ Iio (t / @A@) by
      simp only [mem_Iio]; intro h'; exact h (by linarith))]

lemma fibreA {d : ℕ} (hd : d < @M@) (s : ℝ) :
    ∫ t in cellS d, kA @A@ (s, t) = clampF (1/@A@ - PR d) 1 (PR (d+1) - PR d) s := by
  have hlt := PR_lt hd
  rw [setInt_cellS hd, intervalIntegral.integral_of_le hlt.le]
  simp_rw [kA_ind s]
  rw [setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one, Ioc_inter_Iic,
    Real.volume_real_Ioc]
  unfold clampF
  rw [max_comm, ← min_sub_sub_right]
  congr 2; ring

lemma fibreB1 {d : ℕ} (hd : d < @M@) (s : ℝ) :
    ∫ t in cellS d, kB @A@ (s, t) = clampF (PR (d+1)) @A@ (PR (d+1) - PR d) s := by
  have hlt := PR_lt hd
  rw [setInt_cellS hd, intervalIntegral.integral_of_le hlt.le]
  simp_rw [kB_ind1 s]
  rw [setIntegral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one, Ioc_inter_Ioi,
    Real.volume_real_Ioc]
  unfold clampF
  rw [max_comm, ← min_sub_sub_left]

lemma fibreB2 {c : ℕ} (hc : c < @M@) (t : ℝ) :
    ∫ s in cellS c, kB @A@ (s, t)
      = (PR (c+1) - PR c) - clampF (PR (c+1)) (1/@A@) (PR (c+1) - PR c) t := by
  have hlt := PR_lt hc
  rw [setInt_cellS hc, intervalIntegral.integral_of_le hlt.le]
  simp_rw [fun s => kB_ind2 s t]
  rw [setIntegral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
    vol_Ioc_Iio hlt.le]
  unfold clampF
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-! ## Indicator bookkeeping -/

lemma int_ind_mul {S Wd : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Wd) (f φ : ℝ → ℝ) :
    ∫ x in Wd, S.indicator f x * φ x = ∫ x in S, f x * φ x := by
  have : (fun x => S.indicator f x * φ x) = S.indicator (fun x => f x * φ x) := by
    ext x; rw [indicator_mul_left]
  rw [this, setIntegral_indicator hS, inter_eq_right.mpr hsub]

lemma mul_one_ind (f : ℝ → ℝ) (S : Set ℝ) (t : ℝ) :
    f t * S.indicator (fun _ => (1:ℝ)) t = S.indicator f t := by
  by_cases h : t ∈ S <;> simp [h]

lemma fib_one_A {d : ℕ} (hd : d < @M@) (hds : cellS d ⊆ Icc (0:ℝ) (1/@A@)) (s : ℝ) :
    ∫ t in Icc (0:ℝ) (1/@A@), kA @A@ (s, t) * one d t = clampF (1/@A@ - PR d) 1 (PR (d+1) - PR d) s := by
  unfold one
  simp_rw [mul_one_ind (fun t => kA @A@ (s, t))]
  rw [setIntegral_indicator (cellS_meas d), inter_eq_right.mpr hds, fibreA hd]

lemma fib_one_B1 {d : ℕ} (hd : d < @M@) (hds : cellS d ⊆ Icc (0:ℝ) 1) (s : ℝ) :
    ∫ t in Icc (0:ℝ) 1, kB @A@ (s, t) * one d t = clampF (PR (d+1)) @A@ (PR (d+1) - PR d) s := by
  unfold one
  simp_rw [mul_one_ind (fun t => kB @A@ (s, t))]
  rw [setIntegral_indicator (cellS_meas d), inter_eq_right.mpr hds, fibreB1 hd]

lemma fib_one_B2 {c : ℕ} (hc : c < @M@) (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@)) (t : ℝ) :
    ∫ s in Icc (0:ℝ) (1/@A@), kB @A@ (s, t) * one c s
      = (PR (c+1) - PR c) - clampF (PR (c+1)) (1/@A@) (PR (c+1) - PR c) t := by
  unfold one
  simp_rw [mul_one_ind (fun s => kB @A@ (s, t))]
  rw [setIntegral_indicator (cellS_meas c), inter_eq_right.mpr hcs, fibreB2 hc]

/-! ## Areas and first-order terms -/

lemma A_one_one {c d : ℕ} (hc : c < @M@) (hd : d < @M@) (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@))
    (hds : cellS d ⊆ Icc (0:ℝ) (1/@A@)) :
    A @A@ (one c) (one d) = ∫ s in PR c..PR (c+1), clampF (1/@A@ - PR d) 1 (PR (d+1) - PR d) s := by
  rw [A_iter (good_one c) (good_one d)]
  simp_rw [fib_one_A hd hds]
  unfold one
  rw [int_ind_mul (cellS_meas c) hcs, setInt_cellS hc]
  exact intervalIntegral.integral_congr (fun x _ => by ring)

lemma A_dev_one (hg : Adm g0 g1) (r : ℕ) {c d : ℕ} (hc : c < @M@) (hd : d < @M@)
    (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@)) (hds : cellS d ⊆ Icc (0:ℝ) (1/@A@)) :
    A @A@ (dev g0 g1 r c) (one d)
      = ∫ s in PR c..PR (c+1), (gcol g0 g1 r s - mN g0 g1 r c) * clampF (1/@A@ - PR d) 1 (PR (d+1) - PR d) s := by
  rw [A_iter (good_dev hg r c) (good_one d)]
  simp_rw [fib_one_A hd hds]
  unfold dev
  rw [int_ind_mul (cellS_meas c) hcs, setInt_cellS hc]

lemma A_one_dev (hg : Adm g0 g1) (q : ℕ) {c d : ℕ} (hc : c < @M@) (hd : d < @M@)
    (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@)) (hds : cellS d ⊆ Icc (0:ℝ) (1/@A@)) :
    A @A@ (one c) (dev g0 g1 q d)
      = ∫ t in PR d..PR (d+1), (gcol g0 g1 q t - mN g0 g1 q d) * clampF (1/@A@ - PR c) 1 (PR (c+1) - PR c) t := by
  rw [A_symm]; exact A_dev_one hg q hd hc hds hcs

lemma B_one_one {c d : ℕ} (hc : c < @M@) (hd : d < @M@) (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@))
    (hds : cellS d ⊆ Icc (0:ℝ) 1) :
    B @A@ (one c) (one d) = ∫ s in PR c..PR (c+1), clampF (PR (d+1)) @A@ (PR (d+1) - PR d) s := by
  rw [B_iter_left (good_one c) (good_one d)]
  simp_rw [fib_one_B1 hd hds]
  unfold one
  rw [int_ind_mul (cellS_meas c) hcs, setInt_cellS hc]
  exact intervalIntegral.integral_congr (fun x _ => by ring)

lemma B_dev_one (hg : Adm g0 g1) (r : ℕ) {c d : ℕ} (hc : c < @M@) (hd : d < @M@)
    (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@)) (hds : cellS d ⊆ Icc (0:ℝ) 1) :
    B @A@ (dev g0 g1 r c) (one d)
      = ∫ s in PR c..PR (c+1), (gcol g0 g1 r s - mN g0 g1 r c) * clampF (PR (d+1)) @A@ (PR (d+1) - PR d) s := by
  rw [B_iter_left (good_dev hg r c) (good_one d)]
  simp_rw [fib_one_B1 hd hds]
  unfold dev
  rw [int_ind_mul (cellS_meas c) hcs, setInt_cellS hc]

lemma B_one_dev (hg : Adm g0 g1) (q : ℕ) {c d : ℕ} (hc : c < @M@) (hd : d < @M@)
    (hcs : cellS c ⊆ Icc (0:ℝ) (1/@A@)) (hds : cellS d ⊆ Icc (0:ℝ) 1) :
    B @A@ (one c) (dev g0 g1 q d)
      = -∫ t in PR d..PR (d+1), (gcol g0 g1 q t - mN g0 g1 q d) * clampF (PR (c+1)) (1/@A@) (PR (c+1) - PR c) t := by
  have hltd := PR_lt hd
  rw [B_iter_right (good_one c) (good_dev hg q d)]
  simp_rw [fib_one_B2 hc hcs]
  unfold dev
  rw [int_ind_mul (cellS_meas d) hds, setInt_cellS hd]
  have ig0 : IntervalIntegrable (gcol g0 g1 q) volume (PR d) (PR (d+1)) :=
    iint_of_bdd (gcol_meas hg q) hltd.le (fun x _ => gcol_bd hg q x)
  have ig : IntervalIntegrable (fun t => gcol g0 g1 q t - mN g0 g1 q d) volume (PR d) (PR (d+1)) :=
    ig0.sub intervalIntegrable_const
  have igψ : IntervalIntegrable
      (fun t => (gcol g0 g1 q t - mN g0 g1 q d) * clampF (PR (c+1)) (1/@A@) (PR (c+1) - PR c) t)
      volume (PR d) (PR (d+1)) :=
    ig.mul_continuousOn (clampF_cont _ _ _).continuousOn
  have e : (fun t => (gcol g0 g1 q t - mN g0 g1 q d)
        * ((PR (c+1) - PR c) - clampF (PR (c+1)) (1/@A@) (PR (c+1) - PR c) t))
      = fun t => (PR (c+1) - PR c) * (gcol g0 g1 q t - mN g0 g1 q d)
        - (gcol g0 g1 q t - mN g0 g1 q d) * clampF (PR (c+1)) (1/@A@) (PR (c+1) - PR c) t := by
    ext t; ring
  rw [e, intervalIntegral.integral_sub (ig.const_mul _) igψ, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ig0 intervalIntegrable_const, int_gcol q hd,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ## Generic rectangle integrals: B1 bounds and the cross bound -/

def Jk (k : ℝ × ℝ → ℝ) (a b c d : ℝ) (U V : ℝ → ℝ) : ℝ :=
  ∫ p in Icc a b ×ˢ Icc c d, k p * (U p.1 * V p.2) ∂(volume.prod volume)

lemma A_Jk (U V : ℝ → ℝ) : A @A@ U V = Jk (kA @A@) 0 (1/@A@) 0 (1/@A@) U V := rfl
lemma B_Jk (U V : ℝ → ℝ) : B @A@ U V = Jk (kB @A@) 0 (1/@A@) 0 1 U V := rfl

lemma kA_nonneg (p : ℝ × ℝ) : 0 ≤ kA @A@ p := by unfold kA; split_ifs <;> norm_num
lemma kA_le_one (p : ℝ × ℝ) : kA @A@ p ≤ 1 := by unfold kA; split_ifs <;> norm_num
lemma kB_nonneg (p : ℝ × ℝ) : 0 ≤ kB @A@ p := by unfold kB; split_ifs <;> norm_num
lemma kB_le_one (p : ℝ × ℝ) : kB @A@ p ≤ 1 := by unfold kB; split_ifs <;> norm_num

lemma intOn_prod2 {U V : ℝ → ℝ} (hU : Good U) (hV : Good V) (a b c d : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => U p.1 * V p.2) (Icc a b ×ˢ Icc c d) (volume.prod volume) := by
  obtain ⟨C, hC0, hC⟩ := hU.bdd; obtain ⟨D, hD0, hD⟩ := hV.bdd
  exact integrableOn_rect (f := fun p : ℝ × ℝ => U p.1 * V p.2)
    ((hU.meas.comp measurable_fst).mul (hV.meas.comp measurable_snd))
    (C := C * D) (fun p => by
      show |U p.1 * V p.2| ≤ C * D
      rw [abs_mul]; exact mul_le_mul (hC _) (hD _) (abs_nonneg _) hC0) _ _ _ _

lemma intOn_kprod {k : ℝ × ℝ → ℝ} (hk : Measurable k) (hk1 : ∀ p, |k p| ≤ 1) {U V : ℝ → ℝ}
    (hU : Good U) (hV : Good V) (a b c d : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => k p * (U p.1 * V p.2)) (Icc a b ×ˢ Icc c d) (volume.prod volume) := by
  obtain ⟨C, hC⟩ := integrand_bdd hk1 hU hV
  exact integrableOn_rect (hk.mul ((hU.meas.comp measurable_fst).mul (hV.meas.comp measurable_snd)))
    hC _ _ _ _

lemma Jk_B1a {k : ℝ × ℝ → ℝ} (hk : Measurable k) (hk0 : ∀ p, 0 ≤ k p) (hk1 : ∀ p, k p ≤ 1)
    {u v e f : ℝ → ℝ} (hu : Good u) (hv : Good v) (he : Good e) (hf : Good f)
    (hpt : ∀ x y, 0 ≤ u x * v y + e x * f y) (a b c d : ℝ) :
    -Jk k a b c d e f ≤ Jk k a b c d u v := by
  unfold Jk
  have habs : ∀ p, |k p| ≤ 1 := fun p => abs_le.mpr ⟨by linarith [hk0 p], hk1 p⟩
  have i1 := intOn_kprod hk habs hu hv a b c d
  have i2 := intOn_kprod hk habs he hf a b c d
  have h : 0 ≤ ∫ p in Icc a b ×ˢ Icc c d, (k p * (u p.1 * v p.2) + k p * (e p.1 * f p.2))
      ∂(volume.prod volume) := by
    apply setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
    intro p _
    have := mul_nonneg (hk0 p) (hpt p.1 p.2)
    linarith [this]
  rw [integral_add i1 i2] at h
  linarith

lemma Jk_B1b {k : ℝ × ℝ → ℝ} (hk : Measurable k) (hk0 : ∀ p, 0 ≤ k p) (hk1 : ∀ p, k p ≤ 1)
    {u v e f : ℝ → ℝ} (hu : Good u) (hv : Good v) (he : Good e) (hf : Good f)
    (hpt : ∀ x y, u x * v y ≤ e x * f y) (a b c d : ℝ) :
    (∫ x in Icc a b, u x) * (∫ y in Icc c d, v y)
        - ((∫ x in Icc a b, e x) * (∫ y in Icc c d, f y) - Jk k a b c d e f)
      ≤ Jk k a b c d u v := by
  unfold Jk
  have habs : ∀ p, |k p| ≤ 1 := fun p => abs_le.mpr ⟨by linarith [hk0 p], hk1 p⟩
  have i1 := intOn_kprod hk habs hu hv a b c d
  have i2 := intOn_kprod hk habs he hf a b c d
  have i3 := intOn_prod2 hu hv a b c d
  have i4 := intOn_prod2 he hf a b c d
  have h : 0 ≤ ∫ p in Icc a b ×ˢ Icc c d,
      (((e p.1 * f p.2 - u p.1 * v p.2) - k p * (e p.1 * f p.2)) + k p * (u p.1 * v p.2))
      ∂(volume.prod volume) := by
    apply setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
    intro p _
    have := mul_nonneg (sub_nonneg.2 (hk1 p)) (sub_nonneg.2 (hpt p.1 p.2))
    linarith [this]
  have i6 : IntegrableOn (fun p : ℝ × ℝ => e p.1 * f p.2 - u p.1 * v p.2) (Icc a b ×ˢ Icc c d)
      (volume.prod volume) := i4.sub i3
  have i5 : IntegrableOn (fun p : ℝ × ℝ => e p.1 * f p.2 - u p.1 * v p.2 - k p * (e p.1 * f p.2))
      (Icc a b ×ˢ Icc c d) (volume.prod volume) := i6.sub i2
  rw [integral_add i5 i1, integral_sub i6 i2, integral_sub i4 i3,
    setIntegral_prod_mul, setIntegral_prod_mul] at h
  linarith

lemma Jk_cross {k : ℝ × ℝ → ℝ} (hk : Measurable k) (hk0 : ∀ p, 0 ≤ k p) (hk1 : ∀ p, k p ≤ 1)
    {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) (a b c d : ℝ) (h0 : ∫ y in Icc c d, g y = 0) :
    |Jk k a b c d f g| ≤ 1/2 * ((∫ x in Icc a b, |f x|) * ∫ y in Icc c d, |g y|) := by
  unfold Jk
  have habs : ∀ p, |k p| ≤ 1 := fun p => abs_le.mpr ⟨by linarith [hk0 p], hk1 p⟩
  have habs' : ∀ p, |k p - 1/2| ≤ 1 := fun p => abs_le.mpr ⟨by linarith [hk0 p], by linarith [hk1 p]⟩
  have hhalf : ∀ p, |k p - 1/2| ≤ 1/2 := fun p => abs_le.mpr ⟨by linarith [hk0 p], by linarith [hk1 p]⟩
  have i1 := intOn_kprod hk habs hf hg a b c d
  have i2 := intOn_prod2 hf hg a b c d
  have i3 := intOn_kprod (hk.sub measurable_const) habs' hf hg a b c d
  have e : ∫ p in Icc a b ×ˢ Icc c d, k p * (f p.1 * g p.2) ∂(volume.prod volume)
      = ∫ p in Icc a b ×ˢ Icc c d, (k p - 1/2) * (f p.1 * g p.2) ∂(volume.prod volume) := by
    have : ∫ p in Icc a b ×ˢ Icc c d, (k p - 1/2) * (f p.1 * g p.2) ∂(volume.prod volume)
        = (∫ p in Icc a b ×ˢ Icc c d, k p * (f p.1 * g p.2) ∂(volume.prod volume))
          - ∫ p in Icc a b ×ˢ Icc c d, 1/2 * (f p.1 * g p.2) ∂(volume.prod volume) := by
      rw [← integral_sub i1 (i2.const_mul _)]
      congr 1; ext p; ring
    rw [this, integral_const_mul, setIntegral_prod_mul, h0]; ring
  rw [e, ← setIntegral_prod_mul, ← integral_const_mul]
  calc |∫ p in Icc a b ×ˢ Icc c d, (k p - 1/2) * (f p.1 * g p.2) ∂(volume.prod volume)|
      ≤ ∫ p in Icc a b ×ˢ Icc c d, |(k p - 1/2) * (f p.1 * g p.2)| ∂(volume.prod volume) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p in Icc a b ×ˢ Icc c d, 1/2 * (|f p.1| * |g p.2|) ∂(volume.prod volume) := by
        apply setIntegral_mono_on i3.abs ((intOn_prod2 hf.abs' hg.abs' a b c d).const_mul _)
          (measurableSet_Icc.prod measurableSet_Icc)
        intro p _
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hhalf p) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-! ## L¹ size of a deviation -/

lemma abs_dev_pt {v X : ℝ} (hv : |v| ≤ 1) (hX : |X| ≤ 1) : |v - X| ≤ 1 - X * v := by
  obtain ⟨v1, v2⟩ := abs_le.mp hv; obtain ⟨X1, X2⟩ := abs_le.mp hX
  rw [abs_le]; constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 X2) (by linarith : (0:ℝ) ≤ v + 1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 v2) (by linarith : (0:ℝ) ≤ 1 + X)]

lemma l1_dev (hg : Adm g0 g1) (r : ℕ) {c : ℕ} (hc : c < @M@) {S : Set ℝ} (hsub : cellS c ⊆ S) :
    ∫ x in S, |dev g0 g1 r c x| ≤ (PR (c+1) - PR c) * (1 - mN g0 g1 r c ^ 2) := by
  have hlt := PR_lt hc
  have e : (fun x => |dev g0 g1 r c x|)
      = (cellS c).indicator (fun x => |gcol g0 g1 r x - mN g0 g1 r c|) := by
    ext x; unfold dev; by_cases h : x ∈ cellS c <;> simp [h]
  rw [e, setIntegral_indicator (cellS_meas c), inter_eq_right.mpr hsub, setInt_cellS hc]
  have hX := mN_bd hg r hc
  have ig0 := iint_of_bdd (gcol_meas hg r) hlt.le (fun x _ => gcol_bd hg r x)
  calc ∫ x in PR c..PR (c+1), |gcol g0 g1 r x - mN g0 g1 r c|
      ≤ ∫ x in PR c..PR (c+1), (1 - mN g0 g1 r c * gcol g0 g1 r x) :=
        intervalIntegral.integral_mono_on hlt.le (ig0.sub intervalIntegrable_const).abs
          (intervalIntegrable_const.sub (ig0.const_mul _))
          (fun x _ => abs_dev_pt (gcol_bd hg r x) hX)
    _ = (PR (c+1) - PR c) * (1 - mN g0 g1 r c ^ 2) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (ig0.const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, int_gcol r hc,
          smul_eq_mul]
        ring

lemma l1_dev_nonneg (r c : ℕ) (S : Set ℝ) : 0 ≤ ∫ x in S, |dev g0 g1 r c x| :=
  integral_nonneg (fun _ => abs_nonneg _)

/-! ## Pointwise facts for the B1 bounds -/

lemma pair_nonneg (hg : Adm g0 g1) (r q c d : ℕ) (x y : ℝ) :
    0 ≤ ucell g0 g1 r c x * ucell g0 g1 q d y + one c x * one d y := by
  unfold ucell one
  by_cases hx : x ∈ cellS c <;> by_cases hy : y ∈ cellS d <;> simp [hx, hy]
  have h := abs_le.mp (show |gcol g0 g1 r x * gcol g0 g1 q y| ≤ 1 by
    rw [abs_mul]; nlinarith [gcol_bd hg r x, gcol_bd hg q y, abs_nonneg (gcol g0 g1 r x),
      abs_nonneg (gcol g0 g1 q y)])
  linarith [h.1]

lemma pair_le (hg : Adm g0 g1) (r q c d : ℕ) (x y : ℝ) :
    ucell g0 g1 r c x * ucell g0 g1 q d y ≤ one c x * one d y := by
  unfold ucell one
  by_cases hx : x ∈ cellS c <;> by_cases hy : y ∈ cellS d <;> simp [hx, hy]
  have h := abs_le.mp (show |gcol g0 g1 r x * gcol g0 g1 q y| ≤ 1 by
    rw [abs_mul]; nlinarith [gcol_bd hg r x, gcol_bd hg q y, abs_nonneg (gcol g0 g1 r x),
      abs_nonneg (gcol g0 g1 q y)])
  linarith [h.2]

/-! ## Cells inside the windows -/

theorem gP_half : ∀ c < @M@, Pq c < 1/@A@ → Pq (c+1) ≤ 1/@A@ := by decide +kernel

lemma cellS_sub01 {c : ℕ} (hc : c < @M@) : cellS c ⊆ Icc (0:ℝ) 1 :=
  (cellS_sub c).trans (Icc_subset_Icc (PR_range (k := c) (by omega)).1
    (PR_range (k := c + 1) (by omega)).2)

lemma cellS_sub_half {c : ℕ} (hc : c < @M@) (h : Pq (c+1) ≤ 1/@A@) : cellS c ⊆ Icc (0:ℝ) (1/@A@) :=
  (cellS_sub c).trans (Icc_subset_Icc (PR_range (k := c) (by omega)).1
    (by have := PR_le h; norm_num at this; exact this))

end Axay34.@NS@.Cl
