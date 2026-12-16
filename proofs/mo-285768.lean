import OMAStatements.S_mo_285768
import Mathlib

/-!
Universal closedness descends along the surjective morphism.
Connectedness passes to its continuous image.
-/

open AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_285768.main := by
  intro X Y S f g _ _ _ _
  have : UniversallyClosed g := UniversallyClosed.of_comp_surjective f g
  exact ⟨{ }, fun _ => f.surjective.connectedSpace f.continuous⟩
