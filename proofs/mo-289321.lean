import OMAStatements.S_mo_289321
import Mathlib

/-!
Expand the two determinants and use multiplicativity for the change of basis.
-/

open OMA.S_mo_289321 in
theorem OMA.solution : type_of% @OMA.S_mo_289321.main := by
  intro R _ a x y
  refine ⟨?_, ?_, ?_⟩
  · simp [normFormDisc, coeffMatrix, Matrix.det_fin_two]
    ring
  · simp [normFormDisc, coeffMatrix, Matrix.det_fin_two]
    ring
  · intro g hg
    rw [Matrix.det_mul, hg, mul_one]
    rfl
