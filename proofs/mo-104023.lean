import OMAStatements.S_mo_104023
import Mathlib

/-!
Use the Bezout combination of the two invariants.
The inertia operator fixes the test point by evaluation on both inputs.
-/

open OMA.S_mo_104023 in
theorem OMA.solution : type_of% @OMA.S_mo_104023.main := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · intro d h g
    have e : (1 : Int) = 9 * c4 1 1 - 8 * discr 1 1 1 0 := by decide
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right g _)
  · intro x
    simp [equation]
  · intro i
    cases i <;> decide
  · intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterateDiff, ih]
      funext i
      cases i <;> rfl
