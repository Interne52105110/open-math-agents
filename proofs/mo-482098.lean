import OMAStatements.S_mo_482098
import Mathlib

/-!
Use the universal linear equivalence and its inverse on derivations.
Essential finite type gives the finiteness instance.
-/

theorem OMA.solution : type_of% @OMA.S_mo_482098.main := by
  constructor
  · intro R S M _ _ _ _ _ _ _
    refine ⟨⟨KaehlerDifferential.linearMapEquivDerivation R S⟩, ?_⟩
    intro d
    refine ⟨d.liftKaehlerDifferential, d.liftKaehlerDifferential_comp_D, ?_⟩
    intro f hf
    apply Derivation.liftKaehlerDifferential_unique
    rw [d.liftKaehlerDifferential_comp]
    exact Derivation.ext hf
  · intros
    infer_instance
