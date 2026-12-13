import OMAStatements.S_mo_266553
import Mathlib

/-!
The imaginary part bounds the denominator from below. Square the reciprocal bound and integrate the resulting nonnegative comparison.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_266553.main := by
  intro n z hz
  have bound (ξ : EuclideanSpace ℝ (Fin n)) :
      ‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
    rw [norm_inv]
    apply (inv_le_inv₀ (by
      have h := Complex.abs_im_le_norm (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h
      exact (abs_pos.mpr hz).trans_le h) (abs_pos.mpr hz)).mpr
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using Complex.abs_im_le_norm (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)
  refine ⟨bound, ?_⟩
  intro _ _ μ f _ hf
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hf.const_mul _) ?_
  · filter_upwards with ξ
    change 0 ≤ _ * _
    positivity
  · filter_upwards with ξ
    rw [div_eq_mul_inv, norm_mul, mul_pow, mul_comm (|z.im|⁻¹ ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bound ξ) 2)
        (sq_nonneg _)) (sq_nonneg _)
