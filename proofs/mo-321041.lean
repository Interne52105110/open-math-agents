import OMAStatements.S_mo_321041
import Mathlib

/-!
Choose two intermediate exponents inside the strip. The gap absorbs the extra
factor of absolute value of x when differentiating under the integral.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_321041.main := by
  intro a _ f hf hint z hz
  change |z.im| < a at hz
  obtain ⟨b, hb, hba⟩ := exists_between hz
  obtain ⟨c, hc, hca⟩ := exists_between hba
  let F := fun (w : ℂ) (x : ℝ) => Complex.exp (-Complex.I * w * (x : ℂ)) * f x
  let D := fun (w : ℂ) (x : ℝ) => Complex.exp (-Complex.I * w * (x : ℂ)) *
    (-Complex.I * (x : ℂ)) * f x
  have meas (w : ℂ) : AEStronglyMeasurable (F w) volume :=
    (show Continuous (fun x : ℝ => Complex.exp (-Complex.I * w * (x : ℂ))) by
      fun_prop).aestronglyMeasurable.mul hf
  have bound (w : ℂ) (hw : |w.im| < b) (x : ℝ) :
      ‖Complex.exp (-Complex.I * w * (x : ℂ))‖ ≤ Real.exp (b * |x|) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero, zero_mul, mul_zero,
      sub_zero, neg_one_mul, zero_sub, neg_neg]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right hw.le (abs_nonneg _)))
  have hi (d : ℝ) (hd : d < a) : Integrable (fun x : ℝ => Real.exp (d * |x|) * ‖f x‖) := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] using (hint d hd).norm
  have hiF : Integrable (F z) := by
    apply (hi b hba).mono' (meas z)
    filter_upwards with x
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (bound z hb x) (norm_nonneg _)
  have hs : {w : ℂ | |w.im| < b} ∈ nhds z :=
    (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds hb
  have hd : AEStronglyMeasurable (D z) volume :=
    (show Continuous (fun x : ℝ => Complex.exp (-Complex.I * z * (x : ℂ)) *
      (-Complex.I * (x : ℂ))) by fun_prop).aestronglyMeasurable.mul hf
  suffices DifferentiableAt ℂ (fun w => ∫ x, F w x) z from this.differentiableWithinAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    hs (Filter.Eventually.of_forall meas) hiF hd ?_
    ((hi c hca).const_mul (c - b)⁻¹) ?_).2.differentiableAt
  · filter_upwards with x
    intro w hw
    unfold D
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (mul_le_mul_of_nonneg_right (bound w hw x) (abs_nonneg x)).trans
    rw [le_inv_mul_iff₀ (sub_pos.mpr hc)]
    calc
      _ = ((c - b) * |x|) * Real.exp (b * |x|) := by ring
      _ ≤ Real.exp ((c - b) * |x|) * Real.exp (b * |x|) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((c - b) * |x|)])
          (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  · filter_upwards with x
    intro w _
    simpa [F, D] using ((((hasDerivAt_id' w).const_mul (-Complex.I)).mul_const
      (x : ℂ)).cexp.mul_const (f x))
