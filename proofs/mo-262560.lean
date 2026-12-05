import OMAStatements.S_mo_262560
import Mathlib

/-!
With `z = B / A` (a unit complex number), the path `t ↦ A * exp (t * log z)` is continuous,
starts at `A`, ends at `A * z = B`, and has modulus `exp (t * log ‖z‖) = 1` throughout.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, norm_zero] at hA
    exact zero_ne_one hA
  have hz : ‖B / A‖ = 1 := by rw [norm_div, hA, hB, div_one]
  have hz0 : B / A ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  refine ⟨fun t => A * Complex.exp (t * Complex.log (B / A)), by fun_prop, ?_, ?_, ?_⟩
  · simp
  · simp only [Complex.ofReal_one, one_mul]
    rw [Complex.exp_log hz0]
    linear_combination B * (mul_inv_cancel₀ hA0)
  · intro t
    dsimp only
    rw [norm_mul, hA, one_mul, Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re, hz,
      Real.log_one, mul_zero, Real.exp_zero]
