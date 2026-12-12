import OMAStatements.S_mo_434052
import Mathlib

/-!
In the coordinate basis each diagonal entry is the indicator of a fixed point.
-/

theorem OMA.solution : type_of% @OMA.S_mo_434052.main := by
  intro G X _ _ _ _ g
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ X), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr]
  change (∑ x : X, Pi.basisFun ℚ X x (g • x)) = _
  simp [Pi.basisFun_apply, Pi.single_apply]
