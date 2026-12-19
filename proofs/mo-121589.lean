import OMAStatements.S_mo_121589
import Mathlib

/-!
Split the exponential at the shift and evaluate the integral multiple of the period.
-/

theorem OMA.solution : type_of% @OMA.S_mo_121589.main := by
  intro m τ
  change Complex.exp (_ * (τ + 1)) = _
  rw [mul_add, mul_one, Complex.exp_add, mul_comm (2 * (Real.pi : ℂ) * Complex.I) (m : ℂ),
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]
