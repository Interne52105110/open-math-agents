import OMAStatements.S_mo_243647
import Mathlib

/-!
The test-object condition applied to the pullback with its two projections gives the map z, and
conversely any test pair factors through the pullback, so composing the lift with z works.
In the category of types a map is an epimorphism exactly when it is surjective, and surjectivity
of the two-orientation map is the stated condition on pairs.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_243647.main := by
  refine ⟨?_, ?_⟩
  · intro C _ R B l r _
    constructor
    · intro h
      exact h (pullback r l) (pullback.fst r l) (pullback.snd r l) pullback.condition
    · rintro ⟨z, hz1, hz2⟩ T x y hxy
      refine ⟨pullback.lift x y hxy ≫ z, ?_, ?_⟩
      · rw [Category.assoc, hz1, ← Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, hz2, ← Category.assoc, pullback.lift_snd]
  · intro R B l r
    refine (CategoryTheory.ofHom_epi_iff_surjective _).trans ⟨?_, ?_⟩
    · intro h a b
      obtain ⟨x | x, hx⟩ := h (a, b)
      · left
        exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
      · right
        exact ⟨x, congrArg Prod.snd hx, congrArg Prod.fst hx⟩
    · rintro h ⟨a, b⟩
      rcases h a b with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      · exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr x, rfl⟩
