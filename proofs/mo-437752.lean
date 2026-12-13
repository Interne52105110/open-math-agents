import OMAStatements.S_mo_437752
import Mathlib

/-!
Evaluate the prime tests and the filtered product directly in the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_437752.main := by
  decide +kernel
