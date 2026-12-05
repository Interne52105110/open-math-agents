import OMAStatements.S_mo_284126
import Mathlib

/-!
This is the theorem of Liouville, which is in Mathlib: a bounded entire function is constant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284126.main := by
  intro f hf hb z w
  exact hf.apply_eq_apply_of_bounded hb z w
