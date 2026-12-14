import OMAStatements.S_mo_70217
import Mathlib

/-!
Combine class group finiteness with the finite generation form of the unit theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_70217.main := by
  intro K _ _
  exact ⟨inferInstance, inferInstance⟩
