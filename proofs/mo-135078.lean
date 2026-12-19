import OMAStatements.S_mo_135078
import Mathlib

/-!
The first part is Mathlib's integral of exp (c x) over an interval, evaluated at 0.
The second part is the integral of a constant over [0, T].
-/

theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  refine ⟨?_, ?_⟩
  · intro a ha T
    rw [integral_exp_mul_complex ha, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  · intro T
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
