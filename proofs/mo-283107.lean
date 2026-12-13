import OMAStatements.S_mo_283107
import Mathlib

/-!
Check each linear map on pure tensors. The counit multiplies adjacent
factors and each application of the coproduct inserts a unit.
-/

open OMA.S_mo_283107 in
theorem OMA.solution : type_of% @OMA.S_mo_283107.main := by
  intro A B _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x y
      simp [counit, mul_assoc]
    · ext x y
      simp [counit, mul_assoc]
    · ext x y
      simp [comul]
    · ext x y
      simp [comul]
  · ext x y
    simp [comul, counit]
  · ext x y
    simp [comul, counit]
  · ext x y
    simp [comul]
