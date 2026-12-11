/-
  Axay34.CellCheck@A@ — kernel checks (by `decide +kernel`) for a = @A@ that
  * every cut cell pair carries valid certificate data,
  * the per-pair coefficients assemble exactly to Q and C of the far-region certificate.
  Written with AI Assistant.
-/
import Axay34.CellCoef@A@

namespace Axay34.@NS@.Cl

open Axay34.Cell

set_option maxRecDepth 100000

def allValid : Bool :=
  (List.range 3).all fun τ => (List.range @M@).all fun c => (List.range @M@).all fun d =>
    decide (cls τ c d ≠ 2) || validE τ c d (cutData τ c d)

theorem allValid_ok : allValid = true := by decide +kernel

theorem valid_of {τ c d : ℕ} (hτ : τ < 3) (hc : c < @M@) (hd : d < @M@) (h : cls τ c d = 2) :
    validE τ c d (cutData τ c d) = true := by
  have := allValid_ok
  simp only [allValid, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this τ hτ c hc d hd with h' | h'
  · exact absurd h h'
  · exact h'

theorem Csp_eq : Csp = @F@.Cc := by decide +kernel

def rowOK (k : ℕ) : Bool := (List.range @M2@).all fun l => decide (Qsp k l + Qsp l k = 2 * QmN k l)

@ROWS@

theorem rowOK_all : ∀ k < @M2@, rowOK k = true := by
  intro k hk
  interval_cases k
@CASES@

theorem Qsp_sym {k l : ℕ} (hk : k < @M2@) (hl : l < @M2@) : Qsp k l + Qsp l k = 2 * QmN k l := by
  have := rowOK_all k hk
  simp only [rowOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
  exact this l hl

end Axay34.@NS@.Cl
