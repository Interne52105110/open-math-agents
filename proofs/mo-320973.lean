import OMAStatements.S_mo_320973
import Mathlib

/-!
Tropical addition is minimum. In a ring an additively idempotent
element vanishes by cancellation, so an embedding forces equality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_320973.main := by
  refine ⟨Tropical.add_self, fun _ _ => Tropical.add_eq_zero_iff.mp, ?_⟩
  rintro S R _ _ h ⟨f, hf⟩ x y
  have hz (a : S) : f a = 0 := by
    apply add_left_cancel (a := f a)
    rw [← map_add, h, add_zero]
  exact hf ((hz x).trans (hz y).symm)
