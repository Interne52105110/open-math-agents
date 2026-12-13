import OMAStatements.S_mo_496657
import Mathlib

/-!
Each shifted summand embeds by the canonical inclusion. Choose the shift giving the desired index.
-/

theorem OMA.solution : type_of% @OMA.S_mo_496657.main := by
  rintro M _ ⟨m, hm⟩ k
  have h (n : ℤ) : Subsingleton (M (m - n)) :=
    ⟨fun _ _ => DirectSum.of_injective (β := fun i : ℤ => M (m - i)) n (Subsingleton.elim _ _)⟩
  simpa using h (m - k)
