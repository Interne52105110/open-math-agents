import OMAStatements.S_mo_332314
import Mathlib

/-!
Write the cardinality as a sum of indicators over `s` and compare termwise: if `g i ≤ y` then
`1 ≤ y * (g i)⁻¹` because `g i > 0`, and otherwise the right-hand term is nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332314.main := by
  intro ι _ s g y hy hg
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := hg i hi
  split_ifs with h1
  · rw [Nat.cast_one, ← div_eq_mul_inv, le_div_iff₀ h]
    linarith
  · rw [Nat.cast_zero]
    exact mul_nonneg hy (inv_nonneg.mpr h.le)
