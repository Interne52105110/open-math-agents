import OMAStatements.S_mo_146571
import Mathlib

/-!
Closed form first: with c = log (f/g), if c = 0 the integrand is constant g = f; otherwise
∫₀¹ g exp (c t) dt = g (exp c - 1) / c = (f - g) / (log f - log g). Measurability then follows
from the closed form, a measurable piecewise function.
-/

theorem OMA.solution : type_of% @OMA.S_mo_146571.main := by
  intro Ω _ f g hf hg hfp hgp
  have closed : ∀ ω, OMA.S_mo_146571.logMean f g ω =
      if f ω = g ω then f ω else (f ω - g ω) / (Real.log (f ω) - Real.log (g ω)) := by
    intro ω
    have hf0 := hfp ω
    have hg0 := hgp ω
    have hc : Real.log (f ω / g ω) = Real.log (f ω) - Real.log (g ω) :=
      Real.log_div hf0.ne' hg0.ne'
    unfold OMA.S_mo_146571.logMean
    split_ifs with h
    · rw [h, div_self hg0.ne', Real.log_one]
      simp only [zero_mul, Real.exp_zero, mul_one, intervalIntegral.integral_const, sub_zero,
        one_smul]
    · have hc0 : Real.log (f ω / g ω) ≠ 0 := by
        intro h0
        apply h
        rw [hc, sub_eq_zero] at h0
        calc f ω = Real.exp (Real.log (f ω)) := (Real.exp_log hf0).symm
          _ = Real.exp (Real.log (g ω)) := by rw [h0]
          _ = g ω := Real.exp_log hg0
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.exp hc0, mul_zero, mul_one, integral_exp,
        Real.exp_zero, smul_eq_mul, Real.exp_log (div_pos hf0 hg0), hc]
      have hB : g ω * (g ω)⁻¹ = 1 := mul_inv_cancel₀ hg0.ne'
      rw [div_eq_mul_inv, div_eq_mul_inv]
      linear_combination ((Real.log (f ω) - Real.log (g ω))⁻¹ * f ω) * hB
  refine ⟨?_, closed⟩
  rw [show OMA.S_mo_146571.logMean f g = fun ω =>
      if f ω = g ω then f ω else (f ω - g ω) / (Real.log (f ω) - Real.log (g ω)) from
    funext closed]
  exact Measurable.ite (measurableSet_eq_fun hf hg) hf
    ((hf.sub hg).div ((Real.measurable_log.comp hf).sub (Real.measurable_log.comp hg)))
