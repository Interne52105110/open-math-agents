import OMAStatements.S_mo_231337
import Mathlib

/-!
Use faithfulness of the action on the roots in a field where the polynomial splits.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231337.main := by
  intro F E _ _ _ p _
  exact Polynomial.Gal.galActionHom_injective p E
