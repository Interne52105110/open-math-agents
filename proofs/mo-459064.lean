import OMAStatements.S_mo_459064
import Mathlib

/-!
Take the vectors one and twice the imaginary unit. The proposed quotient is one half while the tangent is two.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459064.main) := by
  intro h
  have e := h 1 (2 * Complex.I) one_ne_zero (by simp)
    (by intro he; have hr := congrArg Complex.re he; norm_num at hr)
    (by rw [Complex.norm_mul_sin_arg, Complex.norm_mul_sin_arg]; norm_num)
  rw [Complex.tan_arg, Complex.norm_mul_cos_arg, Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg, Complex.norm_mul_sin_arg] at e
  norm_num at e
