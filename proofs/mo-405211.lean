import OMAStatements.S_mo_405211
import Mathlib

/-!
Associativity cancels the middle arguments in the double coboundary.
Both maps use only continuous group operations.
-/

open OMA.S_mo_405211 in
theorem OMA.solution : type_of% @OMA.S_mo_405211.main := by
  constructor
  · intro G A _ _ f t
    simp only [d2, d1, mul_assoc]
    abel
  · intro G A _ _ _ _ _ _
    constructor
    · intro f hf
      unfold d1
      fun_prop
    · intro c hc
      unfold d2
      fun_prop
