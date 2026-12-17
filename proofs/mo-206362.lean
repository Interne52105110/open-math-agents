import OMAStatements.S_mo_206362
import Mathlib

/-!
Use the algebraically closed field instance for the algebraic closure.
-/

theorem OMA.solution : type_of% @OMA.S_mo_206362.main := by
  intro K _
  infer_instance
