import OMAStatements.S_mo_312087
import Mathlib

/-!
This is `circleIntegral.integral_sub_inv_of_mem_ball` from Mathlib: the integral of
`(z - w)⁻¹` over a circle around a point `w` of the open disc is `2 π i`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_312087.main := by
  intro c w R hw
  exact circleIntegral.integral_sub_inv_of_mem_ball hw
