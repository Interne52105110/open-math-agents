import OMAStatements.S_mo_86990
import Mathlib

/-!
Apply the principal ideal ring results for the third and fifth cyclotomic fields.
-/

theorem OMA.solution : type_of% @OMA.S_mo_86990.main := by
  constructor
  · intro K _ _ _
    exact IsCyclotomicExtension.Rat.three_pid K
  · intro K _ _ _
    exact IsCyclotomicExtension.Rat.five_pid K
