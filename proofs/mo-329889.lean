import OMAStatements.S_mo_329889
import Mathlib

/-!
An invertible unit makes the left adjoint fully faithful. The right adjoint then maps each counit component to an isomorphism and reflects it.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_329889.main := by
  intro C D _ _ F G adj _
  constructor
  · intro _ M
    infer_instance
  · intro h
    have := adj.faithful_L_of_mono_unit_app
    have := adj.full_L_of_isSplitEpi_unit_app
    have hc : ∀ Y, IsIso (adj.counit.app Y) := fun Y =>
      isIso_of_reflects_iso (adj.counit.app Y) G
    exact adj.toEquivalence.isEquivalence_inverse
