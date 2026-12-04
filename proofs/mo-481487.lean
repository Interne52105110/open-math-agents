import OMAStatements.S_mo_481487
import Mathlib

/-!
The norm is `√(ε^2 + t^2)`; the substitution `t = ε u` gives the first identity, the
fundamental theorem of calculus with `arsinh` gives the second, and `1/ε < √(1 + 1/ε^2)`
with monotonicity of `log` gives the inequality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_481487.main := by
  intro ε hε
  have hn : ∀ t : ℝ, ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt (ε ^ 2 + t ^ 2) := by
    intro t
    have h := Complex.norm_add_mul_I (-ε) t
    push_cast at h
    rw [h, neg_sq]
  have key : ∀ u : ℝ, 1 / Real.sqrt (u ^ 2 + 1) =
      ε * (fun t : ℝ => 1 / ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖) (ε * u) := by
    intro u
    show 1 / Real.sqrt (u ^ 2 + 1) = ε * (1 / ‖(-ε : ℂ) + ((ε * u : ℝ) : ℂ) * Complex.I‖)
    rw [hn, show ε ^ 2 + (ε * u) ^ 2 = ε ^ 2 * (u ^ 2 + 1) by ring,
      Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le, one_div, one_div, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hε.ne', one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun u : ℝ => 1 / Real.sqrt (u ^ 2 + 1)) = fun u : ℝ =>
        ε * (fun t : ℝ => 1 / ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖) (ε * u) from funext key,
      intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left (a := -1 / ε) (b := 1 / ε)
        (f := fun t : ℝ => 1 / ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖) ε,
      show ε * (-1 / ε) = -1 by field_simp, show ε * (1 / ε) = 1 by field_simp]
  · rw [show (fun u : ℝ => 1 / Real.sqrt (u ^ 2 + 1)) = fun u : ℝ => (Real.sqrt (1 + u ^ 2))⁻¹ by
        funext u; rw [one_div, add_comm]]
    have hc : Continuous fun u : ℝ => (Real.sqrt (1 + u ^ 2))⁻¹ :=
      Continuous.inv₀ (by fun_prop) (fun u => (Real.sqrt_pos.mpr (by positivity)).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_arsinh x)
      (hc.intervalIntegrable _ _), neg_div, Real.arsinh_neg]
    unfold Real.arsinh
    rw [div_pow, one_pow, add_comm (1 / ε)]
    ring
  · have h1 : 1 / ε < Real.sqrt (1 + 1 / ε ^ 2) := by
      rw [Real.lt_sqrt (by positivity), div_pow, one_pow]
      linarith
    have h2 : 2 / ε = 1 / ε + 1 / ε := by ring
    have h3 := Real.log_lt_log (by positivity : (0 : ℝ) < 2 / ε) (by linarith :
      2 / ε < Real.sqrt (1 + 1 / ε ^ 2) + 1 / ε)
    linarith
