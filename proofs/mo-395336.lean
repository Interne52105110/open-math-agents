import OMAStatements.S_mo_395336
import Mathlib

/-!
Use the tensor monoid construction with each braiding. Symmetry identifies the two braidings.
-/

open OMA.S_mo_395336 CategoryTheory MonoidalCategory BraidedCategory in
theorem OMA.solution : type_of% @OMA.S_mo_395336.main := by
  constructor
  · intro C _ _ b
    refine ⟨⟨inferInstance⟩, ?_⟩
    intro M N
    have h (br : BraidedCategory C) :
        ∃ m : MonObj (M.X ⊗ N.X), @MonObj.mul C _ _ _ m =
          @tensorμ C _ _ br M.X N.X M.X N.X ≫ (MonObj.mul ⊗ₘ MonObj.mul) := by
      exact ⟨inferInstance, rfl⟩
    exact ⟨h b, h (reverseBraiding C)⟩
  · intro C _ _ _
    refine ⟨⟨inferInstance, ⟨inferInstance⟩⟩, ?_⟩
    intro M N
    rw [SymmetricCategory.reverseBraiding_eq]
