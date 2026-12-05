import OMAStatements.S_mo_309177
import Mathlib

/-!
If x < -1, then z ^ 2 - 1 ≥ -1 > x, so the set is empty. Otherwise x + 1 ≥ 0 and
z ^ 2 - 1 ≤ x is z ^ 2 ≤ x + 1, which is -√(x+1) ≤ z ≤ √(x+1) by `Real.sq_le`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  ext z
  split_ifs with h
  · simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    nlinarith [sq_nonneg z]
  · rw [not_lt] at h
    rw [Set.mem_ofPred_eq, Set.mem_Icc, ← Real.sq_le (by linarith)]
    constructor <;> intro hz <;> linarith
