import OMAStatements.S_mo_160588
import Mathlib

/-!
Apply the operator norm bound to each argument in turn.
-/

open OMA.S_mo_160588 in
theorem OMA.solution : type_of% @OMA.S_mo_160588.main := by
  intro E F G _ _ _ _ _ _ B x y
  exact ((B x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y))
