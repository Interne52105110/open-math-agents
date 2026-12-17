import OMAStatements.S_mo_132441
import Mathlib

/-!
Completeness follows from completeness of the scalar field.
Apply the operator norm bound to each functional.
-/

theorem OMA.solution : type_of% @OMA.S_mo_132441.main := by
  intro E _ _
  exact ⟨inferInstance, fun f x => f.le_opNorm x⟩
