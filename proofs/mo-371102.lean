import OMAStatements.S_mo_371102
import Mathlib

/-!
Products of compact totally disconnected spaces inherit both properties.
Apply the product instances to copies of the discrete two-point space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371102.main := by
  exact ⟨inferInstance, inferInstance⟩
