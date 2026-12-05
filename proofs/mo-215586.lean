import OMAStatements.S_mo_215586
import Mathlib

/-!
det (A⁻¹ * B) = det A⁻¹ * det B, and det A⁻¹ * det A = 1 when det A is a unit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215586.main := by
  intro n A B h
  rw [Matrix.det_mul, mul_right_comm, Matrix.det_nonsing_inv_mul_det A h, one_mul]
