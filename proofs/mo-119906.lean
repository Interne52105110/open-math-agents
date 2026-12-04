import OMAStatements.S_mo_119906
import Mathlib

/-!
In any normed additive group the translation by `y - x` sends `x` to `y`, maps the closed ball of centre
`c` onto the closed ball of centre `c + (y - x)` with the same radius, and, being injective, preserves and
reflects inclusions. The second claim is the special case of the `p`-adic complex numbers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_119906.main := by
  constructor
  · intro K _ x y
    refine ⟨Equiv.addRight (y - x), ?_, fun c r => ?_, fun A B => ?_⟩
    · show x + (y - x) = y
      abel
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        show dist (w + (y - x)) (c + (y - x)) ≤ r
        rw [dist_add_right]
        exact hw
      · intro hz
        have hz' : dist (z - (y - x) + (y - x)) (c + (y - x)) ≤ r := by
          rw [sub_add_cancel]
          exact hz
        rw [dist_add_right] at hz'
        exact ⟨z - (y - x), hz', sub_add_cancel z (y - x)⟩
    · exact Set.image_subset_image_iff (Equiv.injective _)
  · intro p _ x y _ _
    refine ⟨Equiv.addRight (y - x), ?_, fun c r => ?_, fun A B => ?_⟩
    · show x + (y - x) = y
      abel
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        show dist (w + (y - x)) (c + (y - x)) ≤ r
        rw [dist_add_right]
        exact hw
      · intro hz
        have hz' : dist (z - (y - x) + (y - x)) (c + (y - x)) ≤ r := by
          rw [sub_add_cancel]
          exact hz
        rw [dist_add_right] at hz'
        exact ⟨z - (y - x), hz', sub_add_cancel z (y - x)⟩
    · exact Set.image_subset_image_iff (Equiv.injective _)
