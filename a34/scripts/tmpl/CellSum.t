/-
  Axay34.CellSum@A@ — bookkeeping for the cell inequality, a = @A@ (ported; AI Assistant): the sum over all cell pairs of the
  per-pair lower bounds equals a²·(C + Σ Qsp x x), and Σ Qsp x x is the certificate's xᵀQx.
-/
import Axay34.CellMain@A@

open MeasureTheory Set Finset Axay34.Cell

noncomputable section

namespace Axay34.@NS@.Cl

/-! ## Sparse per-pair matrices -/

def δn (a b : ℕ) : ℚ := if a = b then 1 else 0

def Mpair (τ c d k l : ℕ) : ℚ :=
  δn (k % @M@) c * δn (l % @M@) d * (crossQ τ c d * wQ (k / @M@) * inQ τ (l / @M@))
    + δn (k % @M@) c * δn (l % @M@) c * dgC τ c d (k / @M@) (l / @M@)
    + δn (k % @M@) d * δn (l % @M@) d * dgD τ c d (k / @M@) (l / @M@)

/-! ### Collapsing sums over the @M@ cells (over ℚ) -/

lemma sumM_delta {a : ℕ} (ha : a < @M@) (f : ℕ → ℚ) :
    ∑ c ∈ range @M@, δn a c * f c = f a := by
  simp only [δn, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [mem_range.mpr ha]

lemma sumM_delta' {a : ℕ} (ha : a < @M@) (f : ℕ → ℚ) :
    ∑ c ∈ range @M@, f c * δn a c = f a := by
  rw [← sumM_delta ha f]
  exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)

lemma Mpair_sum (τ k l : ℕ) :
    ∑ c ∈ range @M@, ∑ d ∈ range @M@, Mpair τ c d k l
      = crossQ τ (k % @M@) (l % @M@) * wQ (k / @M@) * inQ τ (l / @M@)
        + if k % @M@ = l % @M@ then
            (∑ d ∈ range @M@, dgC τ (k % @M@) d (k / @M@) (l / @M@))
              + ∑ c ∈ range @M@, dgD τ c (k % @M@) (k / @M@) (l / @M@)
          else 0 := by
  have hk := Nat.mod_lt k (by norm_num : @M@ > 0)
  have hl := Nat.mod_lt l (by norm_num : @M@ > 0)
  unfold Mpair
  simp only [Finset.sum_add_distrib]
  -- part 1
  have p1 : ∑ c ∈ range @M@, ∑ d ∈ range @M@,
      δn (k % @M@) c * δn (l % @M@) d * (crossQ τ c d * wQ (k / @M@) * inQ τ (l / @M@))
      = crossQ τ (k % @M@) (l % @M@) * wQ (k / @M@) * inQ τ (l / @M@) := by
    have : ∀ c ∈ range @M@, ∑ d ∈ range @M@,
        δn (k % @M@) c * δn (l % @M@) d * (crossQ τ c d * wQ (k / @M@) * inQ τ (l / @M@))
        = δn (k % @M@) c * (crossQ τ c (l % @M@) * wQ (k / @M@) * inQ τ (l / @M@)) := by
      intro c _
      rw [← sumM_delta hl (fun d => δn (k % @M@) c * (crossQ τ c d * wQ (k / @M@) * inQ τ (l / @M@)))]
      exact Finset.sum_congr rfl (fun d _ => by ring)
    rw [Finset.sum_congr rfl this, sumM_delta hk]
  -- part 2
  have p2 : ∑ c ∈ range @M@, ∑ d ∈ range @M@,
      δn (k % @M@) c * δn (l % @M@) c * dgC τ c d (k / @M@) (l / @M@)
      = if k % @M@ = l % @M@ then ∑ d ∈ range @M@, dgC τ (k % @M@) d (k / @M@) (l / @M@) else 0 := by
    have : ∀ c ∈ range @M@, ∑ d ∈ range @M@,
        δn (k % @M@) c * δn (l % @M@) c * dgC τ c d (k / @M@) (l / @M@)
        = δn (k % @M@) c * (δn (l % @M@) c * ∑ d ∈ range @M@, dgC τ c d (k / @M@) (l / @M@)) := by
      intro c _
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d _ => by ring)
    rw [Finset.sum_congr rfl this, sumM_delta hk]
    by_cases h : k % @M@ = l % @M@
    · rw [if_pos h]; unfold δn; rw [if_pos h.symm, one_mul]
    · rw [if_neg h]; unfold δn; rw [if_neg (fun h' => h h'.symm), zero_mul]
  -- part 3
  have p3 : ∑ c ∈ range @M@, ∑ d ∈ range @M@,
      δn (k % @M@) d * δn (l % @M@) d * dgD τ c d (k / @M@) (l / @M@)
      = if k % @M@ = l % @M@ then ∑ c ∈ range @M@, dgD τ c (k % @M@) (k / @M@) (l / @M@) else 0 := by
    rw [Finset.sum_comm]
    have : ∀ d ∈ range @M@, ∑ c ∈ range @M@,
        δn (k % @M@) d * δn (l % @M@) d * dgD τ c d (k / @M@) (l / @M@)
        = δn (k % @M@) d * (δn (l % @M@) d * ∑ c ∈ range @M@, dgD τ c d (k / @M@) (l / @M@)) := by
      intro d _
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _ => by ring)
    rw [Finset.sum_congr rfl this, sumM_delta hk]
    by_cases h : k % @M@ = l % @M@
    · rw [if_pos h]; unfold δn; rw [if_pos h.symm, one_mul]
    · rw [if_neg h]; unfold δn; rw [if_neg (fun h' => h h'.symm), zero_mul]
  rw [p1, p2, p3]
  split_ifs <;> ring

theorem Mpair_total {k l : ℕ} :
    ∑ τ ∈ range 3, ∑ c ∈ range @M@, ∑ d ∈ range @M@, Mpair τ c d k l = @AA@ * Qsp k l := by
  simp only [Mpair_sum]
  unfold Qsp
  ring

/-! ### Collapsing sums over the @M2@ cell means (over ℝ) -/

lemma sumM2_delta {e : ℕ} (he : e < @M@) (F : ℕ → ℝ) :
    ∑ k ∈ range @M2@, ((δn (k % @M@) e : ℚ) : ℝ) * F k = F e + F (@M@ + e) := by
  rw [show range @M2@ = range (@M@ + @M@) from rfl, Finset.sum_range_add]
  have h1 : ∀ k ∈ range @M@, ((δn (k % @M@) e : ℚ) : ℝ) * F k = if k = e then F k else 0 := by
    intro k hk
    rw [Nat.mod_eq_of_lt (mem_range.mp hk)]
    unfold δn; split_ifs <;> simp
  have h2 : ∀ k ∈ range @M@, ((δn ((@M@ + k) % @M@) e : ℚ) : ℝ) * F (@M@ + k)
      = if k = e then F (@M@ + k) else 0 := by
    intro k hk
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.mp hk)]
    unfold δn; split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [mem_range.mpr he]

lemma dsum_delta {e1 e2 : ℕ} (h1 : e1 < @M@) (h2 : e2 < @M@) (K : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    ∑ k ∈ range @M2@, ∑ l ∈ range @M2@,
        ((δn (k % @M@) e1 : ℚ) : ℝ) * ((δn (l % @M@) e2 : ℚ) : ℝ) * K (k / @M@) (l / @M@) * x k * x l
      = K 0 0 * x e1 * x e2 + K 0 1 * x e1 * x (@M@ + e2) + K 1 0 * x (@M@ + e1) * x e2
        + K 1 1 * x (@M@ + e1) * x (@M@ + e2) := by
  have d1 : e1 / @M@ = 0 := Nat.div_eq_of_lt h1
  have d1' : (@M@ + e1) / @M@ = 1 := by omega
  have d2 : e2 / @M@ = 0 := Nat.div_eq_of_lt h2
  have d2' : (@M@ + e2) / @M@ = 1 := by omega
  calc ∑ k ∈ range @M2@, ∑ l ∈ range @M2@,
        ((δn (k % @M@) e1 : ℚ) : ℝ) * ((δn (l % @M@) e2 : ℚ) : ℝ) * K (k / @M@) (l / @M@) * x k * x l
      = ∑ k ∈ range @M2@, ((δn (k % @M@) e1 : ℚ) : ℝ) *
          ∑ l ∈ range @M2@, ((δn (l % @M@) e2 : ℚ) : ℝ) * (K (k / @M@) (l / @M@) * x k * x l) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring)
    _ = ∑ k ∈ range @M2@, ((δn (k % @M@) e1 : ℚ) : ℝ) *
          (K (k / @M@) 0 * x k * x e2 + K (k / @M@) 1 * x k * x (@M@ + e2)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [sumM2_delta h2, d2, d2']
    _ = _ := by
        rw [sumM2_delta h1, d1, d1']
        ring

/-- the per-pair lower bound as a constant plus a quadratic form in the @M2@ cell means -/
theorem LB_matrix (τ : ℕ) {c d : ℕ} (hc : c < @M@) (hd : d < @M@) (x : ℕ → ℝ) :
    LBval τ c d (x c) (x (@M@ + c)) (x d) (x (@M@ + d))
      = (constPart τ c d : ℝ)
        + ∑ k ∈ range @M2@, ∑ l ∈ range @M2@, (Mpair τ c d k l : ℝ) * x k * x l := by
  have s1 := dsum_delta hc hd (fun r q => ((crossQ τ c d : ℚ) : ℝ) * ((wQ r : ℚ) : ℝ) * ((inQ τ q : ℚ) : ℝ)) x
  have s2 := dsum_delta hc hc (fun r1 r2 => ((dgC τ c d r1 r2 : ℚ) : ℝ)) x
  have s3 := dsum_delta hd hd (fun q1 q2 => ((dgD τ c d q1 q2 : ℚ) : ℝ)) x
  beta_reduce at s1 s2 s3
  have e : ∀ k l, (Mpair τ c d k l : ℝ) * x k * x l
      = ((δn (k % @M@) c : ℚ) : ℝ) * ((δn (l % @M@) d : ℚ) : ℝ)
          * (((crossQ τ c d : ℚ) : ℝ) * ((wQ (k / @M@) : ℚ) : ℝ) * ((inQ τ (l / @M@) : ℚ) : ℝ)) * x k * x l
        + ((δn (k % @M@) c : ℚ) : ℝ) * ((δn (l % @M@) c : ℚ) : ℝ)
          * ((dgC τ c d (k / @M@) (l / @M@) : ℚ) : ℝ) * x k * x l
        + ((δn (k % @M@) d : ℚ) : ℝ) * ((δn (l % @M@) d : ℚ) : ℝ)
          * ((dgD τ c d (k / @M@) (l / @M@) : ℚ) : ℝ) * x k * x l := by
    intro k l
    unfold Mpair; push_cast; ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [s1, s2, s3]
  unfold LBval constPart dgC dgD inQ wQ
  by_cases hτ : τ = 0
  · subst hτ; simp; push_cast; ring
  · simp [hτ]; push_cast; ring

end Axay34.@NS@.Cl
