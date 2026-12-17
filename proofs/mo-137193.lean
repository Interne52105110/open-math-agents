import OMAStatements.S_mo_137193
import Mathlib

/-!
Apply smoothness of complex differentiable functions at the requested order.
-/

theorem OMA.solution : type_of% @OMA.S_mo_137193.main := by
  intro f hf n
  exact hf.contDiff
