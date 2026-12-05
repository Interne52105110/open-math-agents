import OMAStatements.S_mo_343853
import Mathlib

/-!
This is Ostrowski's theorem for the rationals, available in Mathlib as
`Rat.AbsoluteValue.equiv_real_or_padic`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_343853.main := by
  exact fun f hf => Rat.AbsoluteValue.equiv_real_or_padic f hf
