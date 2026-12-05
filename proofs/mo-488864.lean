import OMAStatements.S_mo_488864
import Mathlib

/-!
Filtered colimits commute with finite limits in the category of types: Mathlib has this as an
instance.
-/

theorem OMA.solution : type_of% @OMA.S_mo_488864.main := by
  intro K _ _
  infer_instance
