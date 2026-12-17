import OMAStatements.S_mo_167902
import Mathlib

/-!
Use the ideal membership criterion for arbitrary infima.
-/

theorem OMA.solution : type_of% @OMA.S_mo_167902.main := by
  intro R _ ι p x
  exact Ideal.mem_iInf
