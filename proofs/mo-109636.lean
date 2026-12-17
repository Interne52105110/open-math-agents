import OMAStatements.S_mo_109636
import Mathlib

/-!
Use well-foundedness of the ordinal order to bound the map below by the identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_109636.main := by
  intro f hf a
  exact hf.le_apply
