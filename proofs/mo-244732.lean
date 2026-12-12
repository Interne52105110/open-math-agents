import OMAStatements.S_mo_244732
import Mathlib

/-!
Use equality of objects to reduce each isomorphism to an automorphism.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_244732.main := by
  intro C _
  constructor
  · intro h
    constructor
    · rintro X Y ⟨e⟩
      exact (h X Y e).choose
    · intro X e
      exact Iso.ext (h X X e).choose_spec
  · rintro ⟨h, k⟩ X Y e
    obtain rfl := h X Y ⟨e⟩
    exact ⟨rfl, congrArg Iso.hom (k X e)⟩
