import OMAStatements.S_mo_315345
import Mathlib

/-!
Apply the discriminant lower bound for extensions of degree greater than one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_315345.main := by
  intro K _ _ h
  exact NumberField.abs_discr_gt_two (K := K) h
