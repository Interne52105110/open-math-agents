import OMAStatements.S_mo_199780
import Mathlib

/-!
Direct application of LinearMap.IsSymmetric.conj_eigenvalue_eq_self.
-/

theorem OMA.solution : type_of% @OMA.S_mo_199780.main := by
  intro E _ _ T hT μ hμ
  exact hT.conj_eigenvalue_eq_self hμ
