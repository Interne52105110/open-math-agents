import OMAStatements.S_mo_371226
import Mathlib

/-!
Both parts reduce to the Gamma integral
`∫ t in Ioi 0, t ^ (a - 1) * exp (-(r * t)) = (1 / r) ^ a * Gamma a` with `a = α + 1`.
Part 1: the norm of the integrand is bounded by `C` times the Gamma-type integrand with
`r = z.re - b`, which is integrable because its integral is positive.
Part 2: the integrand is the coercion of the real Gamma-type integrand with `r = σ - b`.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_371226.main := by
  constructor
  · intro f _ C α b hC hα hf z hz
    have ha : (0:ℝ) < α + 1 := by linarith
    have hr : 0 < z.re - b := by linarith
    have key := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
    have hint : IntegrableOn (fun t : ℝ => t ^ (α + 1 - 1) * Real.exp (-((z.re - b) * t)))
        (Ioi 0) :=
      MeasureTheory.Integrable.of_integral_ne_zero (by rw [key]; positivity)
    have hbound : ∀ t ∈ Ioi (0:ℝ), ‖Complex.exp (-z * (t : ℂ)) * f t‖ ≤
        C * (t ^ (α + 1 - 1) * Real.exp (-((z.re - b) * t))) := by
      intro t ht
      have ht' : (0:ℝ) < t := ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -(z.re * t) := by simp
      rw [hre]
      have h1 := hf t ht'
      have e : t ^ (α + 1 - 1) * Real.exp (-((z.re - b) * t)) =
          Real.exp (-(z.re * t)) * (t ^ α * Real.exp (b * t)) := by
        rw [add_sub_cancel_right, show -((z.re - b) * t) = -(z.re * t) + b * t by ring,
          Real.exp_add]
        ring
      rw [e]
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq (by ring))
    unfold OMA.S_mo_371226.laplace
    calc ‖∫ t in Ioi (0:ℝ), Complex.exp (-z * (t : ℂ)) * f t‖
        ≤ ∫ t in Ioi (0:ℝ), C * (t ^ (α + 1 - 1) * Real.exp (-((z.re - b) * t))) :=
          norm_integral_le_of_norm_le (hint.const_mul C)
            (ae_restrict_of_forall_mem measurableSet_Ioi hbound)
      _ = _ := by rw [integral_const_mul, key]
  · intro α b σ hα hbσ
    have ha : (0:ℝ) < α + 1 := by linarith
    have hr : 0 < σ - b := by linarith
    have key := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
    unfold OMA.S_mo_371226.laplace
    rw [← key, ← integral_complex_ofReal]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    show Complex.exp (-(σ : ℂ) * (t : ℂ)) * ((t ^ α * Real.exp (b * t) : ℝ) : ℂ) =
      ((t ^ (α + 1 - 1) * Real.exp (-((σ - b) * t)) : ℝ) : ℂ)
    rw [show -(σ : ℂ) * (t : ℂ) = ((-(σ * t) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_inj, add_sub_cancel_right,
      show -((σ - b) * t) = -(σ * t) + b * t by ring, Real.exp_add]
    ring
