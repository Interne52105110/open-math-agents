import OMAStatements.S_mo_430877
import Mathlib

/-!
The first part is the Pythagorean identity and the standard derivatives of cos and sin.
For the integral, the integrand is pointwise `sqrt (sin² + cos²) = sqrt 1 = 1`, so the
integral of the constant one over `[0, 2π]` is `2π`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430877.main := by
  refine ⟨fun t => ⟨Real.cos_sq_add_sin_sq t, Real.hasDerivAt_cos t, Real.hasDerivAt_sin t⟩, ?_⟩
  simp only [neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one]
