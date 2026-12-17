import OMAStatements.S_mo_373642
import Mathlib

/-!
Duplicating a word adds an even count. Evaluate the remaining finite tests directly.
-/

open OMA.S_mo_373642 in
theorem OMA.solution : type_of% @OMA.S_mo_373642.main := by
  constructor
  · intro u
    have h (x y : List Nat) : coeff u [x,y,y] = coeff u [x] := by
      by_cases hx : x = u <;> by_cases hy : y = u <;> simp [coeff, hx, hy]
    exact ⟨h [7] a, h [13] b⟩
  · decide +kernel
