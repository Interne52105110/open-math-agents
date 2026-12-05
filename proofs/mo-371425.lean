import OMAStatements.S_mo_371425
import Mathlib

/-!
The ball of radius r around p in the real line is the interval (p - r, p + r), whose diameter
is 2r; dividing by r gives 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371425.main := by
  intro p r hr
  rw [Real.ball_eq_Ioo, Real.diam_Ioo (by linarith), div_eq_iff hr.ne']
  ring
