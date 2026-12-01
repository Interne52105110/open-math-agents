import OMAStatements.S_mo_515596
import Mathlib

/-!
This is the undecidability of the halting problem in Mathlib (`ComputablePred.halting_problem`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_515596.main :=
  fun n => ComputablePred.halting_problem n
