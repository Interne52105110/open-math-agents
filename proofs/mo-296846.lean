import OMAStatements.S_mo_296846
import Mathlib

/-!
The support bound gives an integrable pointwise majorant for each weighted norm.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_296846.main := by
  intro g B hB hg hs k
  let f (x : ℝ) := (Complex.I * (x : ℂ)) ^ k * g x
  have hm (x : ℝ) : ‖f x‖ ≤ B ^ k * ‖g x‖ := by
    by_cases hx : B < |x|
    · simp [f, hs x hx]
    · simp only [f, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hx) _) (norm_nonneg _)
  have hi := hg.norm.const_mul (B ^ k)
  have hf : Integrable f := hi.mono' ((by fun_prop : Continuous
    (fun x : ℝ => (Complex.I * (x : ℂ)) ^ k)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall hm)
  exact ⟨hf, (integral_mono hf.norm hi hm).trans_eq (integral_const_mul _ _ )⟩
