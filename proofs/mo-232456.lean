import OMAStatements.S_mo_232456
import Mathlib

/-!
Apply almost everywhere differentiability for locally bounded variation on the line.
-/

theorem OMA.solution : type_of% @OMA.S_mo_232456.main := by
  intro f hf
  exact hf.ae_differentiableAt
