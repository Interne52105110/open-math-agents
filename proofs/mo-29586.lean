import OMAStatements.S_mo_29586
import Mathlib

/-!
This is the Mathlib lemma `SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable`
(the Laplacian is positive semidefinite, and its quadratic form is a sum of squared differences
over edges).
-/

theorem OMA.solution : type_of% @OMA.S_mo_29586.main := by
  intro V _ _ G _ x
  exact G.lapMatrix_mulVec_eq_zero_iff_forall_reachable
