import OMAStatements.S_mo_462876
import Mathlib

/-!
All entries of the all-ones matrix are 1. Its trace is 2 and its determinant is 0,
so the 2 by 2 characteristic polynomial formula gives X^2 - 2X = X(X - 2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_462876.A]
  · have h1 : OMA.S_mo_462876.A 0 0 + OMA.S_mo_462876.A 1 1 = 2 := by
      norm_num [OMA.S_mo_462876.A]
    have h2 : OMA.S_mo_462876.A 0 0 * OMA.S_mo_462876.A 1 1 -
        OMA.S_mo_462876.A 0 1 * OMA.S_mo_462876.A 1 0 = 0 := by
      norm_num [OMA.S_mo_462876.A]
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, h1, h2, map_zero]
    ring
