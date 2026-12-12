import OMAStatements.S_mo_446253
import Mathlib

/-!
Evaluate the action law at zero to get the cocycle identity. Rearrangement gives the fixed point criterion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_446253.main := by
  intro G H _ _ _ π b
  refine ⟨fun g => (isometry_add_right (b g)).comp (π g).isometry, ?_, ?_⟩
  · constructor
    · rintro ⟨h, _⟩ g k
      simpa [add_comm] using h g k 0
    · intro h
      constructor
      · intro g k v
        simp [map_mul, h, add_comm, add_left_comm]
      · intro v
        have e : b 1 = 0 := by simpa using (h 1 1).symm
        simp [e]
  · apply exists_congr
    intro v
    apply forall_congr'
    intro g
    rw [eq_sub_iff_add_eq, add_comm]
