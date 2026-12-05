import OMAStatements.S_mo_432121
import Mathlib

/-!
An invertible integer matrix has a unit determinant, so the determinant is 1 or -1;
positivity rules out -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432121.main := by
  intro M hM hpos
  rcases Int.isUnit_iff.1 ((Matrix.isUnit_iff_isUnit_det M).1 hM) with h | h
  · exact h
  · omega
