import OMAStatements.S_mo_135526
import Mathlib

/-!
Split off the last summand and substitute the two recurrences to telescope.
-/

open OMA.S_mo_135526 in
theorem OMA.solution : type_of% @OMA.S_mo_135526.main := by
  intro n x y
  induction n with
  | zero => simp [hermitePoly]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.factorial_succ, Nat.cast_mul]
    simp only [hermitePoly]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
