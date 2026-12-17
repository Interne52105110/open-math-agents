import OMAStatements.S_mo_101611
import Mathlib

/-!
Contractibility supplies the path connectedness instance.
-/

theorem OMA.solution : type_of% @OMA.S_mo_101611.main := by
  intro X _ _
  infer_instance
