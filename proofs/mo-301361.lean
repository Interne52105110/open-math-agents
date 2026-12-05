import OMAStatements.S_mo_301361
import Mathlib

/-!
The Gram matrix is 1 by 1, so its determinant is its single entry 1 + 1 + 1 = 3.
The number of two-element subsets of a three-element set is a finite check.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301361.main := by
  refine ⟨?_, by decide⟩
  rw [Matrix.det_unique, Matrix.mul_apply, Fin.sum_univ_three]
  decide
