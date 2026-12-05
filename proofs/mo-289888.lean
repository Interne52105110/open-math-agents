import OMAStatements.S_mo_289888
import Mathlib

/-!
Pythagoras' theorem holds in every real inner product space; Mathlib states it as
`norm_add_sq_eq_norm_sq_add_norm_sq_real`, which applies to EuclideanSpace.
-/

theorem OMA.solution : type_of% @OMA.S_mo_289888.main := by
  intro n x y h
  exact norm_add_sq_eq_norm_sq_add_norm_sq_real h
