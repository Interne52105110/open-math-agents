import OMAStatements.S_mo_143288
import Mathlib

/-!
Apply the graph Laplacian positivity theorem and the formula
for its product with the constant vector of ones.
-/

theorem OMA.solution : type_of% @OMA.S_mo_143288.main := by
  intro V _ _ G _
  exact ⟨G.posSemidef_lapMatrix ℝ, G.lapMatrix_mulVec_const_eq_zero⟩
