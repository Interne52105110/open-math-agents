import OMAStatements.S_mo_283095
import Mathlib

/-!
Both properties are instances for the constructed algebraic closure.
-/

theorem OMA.solution : type_of% @OMA.S_mo_283095.main := by
  intro K _
  exact ⟨inferInstance, inferInstance⟩
