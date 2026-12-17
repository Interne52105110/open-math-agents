import OMAStatements.S_mo_108963
import Mathlib

/-!
Use the mean value theorem for a map with zero derivative on the whole space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_108963.main := by
  intro E _ _ f hf h
  exact is_const_of_fderiv_eq_zero hf h
