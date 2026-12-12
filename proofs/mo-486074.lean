import OMAStatements.S_mo_486074
import Mathlib

/-!
The extra field is a proof, hence unique. Conversely the given
identity is exactly the missing field of the structure.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_486074.main := by
  intro C _ _
  constructor
  · rintro @⟨b, h⟩ @⟨c, k⟩ e
    change b = c at e
    subst c
    rfl
  · intro b
    constructor
    · rintro ⟨s, rfl⟩
      exact s.symmetry
    · exact fun h => ⟨{ toBraidedCategory := b, symmetry := h }, rfl⟩
