import OMAStatements.S_mo_157686
import Mathlib

/-!
Multiplication by the exponential on the unit interval exposes the
nonintegrable reciprocal. Evaluate the raw moments with the Gamma integral,
then expand the centered square.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_157686.main := by
  constructor
  · intro h
    have hi : IntervalIntegrable (fun x : ℝ => Real.exp (-x) / x) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (h.mono_set Ioc_subset_Ioi_self)
    have hh := hi.mul_continuousOn Real.continuous_exp.continuousOn
    simp only [div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_div] at hh
    simp [intervalIntegrable_inv_iff] at hh
  · intro l hl
    let f (t : ℝ) := l * Real.exp (-l * t)
    have mom (n : ℕ) : (∫ t in Ioi (0 : ℝ), t ^ n * f t) =
        l * ((1 / l) ^ (n + 1) * n.factorial) := by
      have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi
        (show 0 < (n : ℝ) + 1 by positivity) hl
      rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
        ← Nat.cast_succ, Real.rpow_natCast] at hh
      simp only [Real.rpow_natCast] at hh
      unfold f
      simp only [neg_mul, mul_left_comm _ l, integral_const_mul]
      exact congrArg (l * ·) hh
    have m₀ : (∫ t in Ioi (0 : ℝ), f t) = 1 := by
      simpa [hl.ne'] using mom 0
    have m₁ : (∫ t in Ioi (0 : ℝ), t * f t) = 1 / l := by
      have h := mom 1
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h
      rw [h, show 1 + 1 = (2 : ℕ) by rfl]
      field_simp
    have m₂ : (∫ t in Ioi (0 : ℝ), t ^ 2 * f t) = 2 / l ^ 2 := by
      rw [mom 2]
      norm_num
      field_simp
    have hi₀ : IntegrableOn f (Ioi 0) := by
      by_contra hn
      exact one_ne_zero (m₀.symm.trans (integral_undef hn))
    have hi₁ : IntegrableOn (fun t => t * f t) (Ioi 0) := by
      by_contra hn
      exact (by positivity : 1 / l ≠ 0) (m₁.symm.trans (integral_undef hn))
    have hi₂ : IntegrableOn (fun t => t ^ 2 * f t) (Ioi 0) := by
      by_contra hn
      exact (by positivity : 2 / l ^ 2 ≠ 0) (m₂.symm.trans (integral_undef hn))
    refine ⟨hi₀, m₀, hi₁, m₁, ?_⟩
    have e : (fun t => (t - 1 / l) ^ 2 * f t) =
        (fun t => (t ^ 2 * f t - (2 / l) * (t * f t)) + (1 / l) ^ 2 * f t) := by
      funext t
      ring
    change IntegrableOn (fun t => (t - 1 / l) ^ 2 * f t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (t - 1 / l) ^ 2 * f t) = _
    rw [e]
    have hsub : Integrable (fun t => t ^ 2 * f t - (2 / l) * (t * f t))
        (volume.restrict (Ioi 0)) := hi₂.integrable.sub (hi₁.integrable.const_mul (2 / l))
    refine ⟨hsub.add (hi₀.integrable.const_mul _), ?_⟩
    rw [integral_add hsub (hi₀.integrable.const_mul _),
      integral_sub hi₂.integrable (hi₁.integrable.const_mul _),
      integral_const_mul, integral_const_mul, m₀, m₁, m₂]
    ring
