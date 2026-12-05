import OMAStatements.S_mo_262133
import Mathlib

/-!
The sum of N copies of t is N * t; dividing by N gives t. The second identity is algebra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262133.main := by
  intro N w t hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  refine ⟨?_, by ring⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_div_cancel_left₀ t hN'
