import OMAStatements.S_mo_347925
import Mathlib

/-!
Use the two homomorphism laws of the representation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_347925.main := by
  intro G _ n φ
  exact ⟨map_one φ, map_mul φ⟩
