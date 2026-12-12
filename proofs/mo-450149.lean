import OMAStatements.S_mo_450149
import Mathlib

/-!
Apply the dilation formula to the weighted integrand. The two scale factors cancel.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_450149.main := by
  intro a ha f
  have h := Measure.integral_comp_mul_left (fun x => f x * |x|⁻¹) a
  simp only [abs_mul, mul_inv, abs_inv, smul_eq_mul] at h
  apply mul_left_cancel₀ (inv_ne_zero (abs_ne_zero.mpr ha))
  rw [← h, ← integral_const_mul]
  congr 1
  funext x
  ring
