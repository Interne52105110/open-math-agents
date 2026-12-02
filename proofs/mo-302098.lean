import OMAStatements.S_mo_302098
import Mathlib

/-!
All four conjuncts are closed statements about an explicit list of six natural numbers, with
decidable membership tests, a finite supremum over pairs and a structurally recursive
destuttering function. They are checked by evaluating the decision procedures in the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_302098.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
