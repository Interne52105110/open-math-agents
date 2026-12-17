import OMAStatements.S_mo_408786
import Mathlib

/-!
The supremum norm bounds each evaluation.
Apply the triangle inequality in the space of bounded continuous functions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_408786.main := by
  intro X _ f g
  exact ⟨f.norm_coe_le_norm, norm_add_le f g⟩
