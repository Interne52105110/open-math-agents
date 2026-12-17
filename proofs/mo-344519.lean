import OMAStatements.S_mo_344519
import Mathlib

/-!
Apply the defining dichotomy for normal subgroups of a simple group.
-/

theorem OMA.solution : type_of% @OMA.S_mo_344519.main := by
  intro G _ _ H h
  exact IsSimpleGroup.eq_bot_or_eq_top_of_normal H h
