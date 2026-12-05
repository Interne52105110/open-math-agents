import OMAStatements.S_mo_214996
import Mathlib

/-!
Expand the 3 x 3 determinant by the explicit formula and simplify with ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_214996.main := by
  intro a b x
  simp [Matrix.det_fin_three]
  ring
