import OMAStatements.S_mo_167476
import Mathlib

/-!
Write n = noise (w - x) and m = marginal w. Since |x| ≤ M almost surely, m w is at least
c * exp (-(a * (|w| + M) ^ 2)) > 0, so the integrand (n / m) ^ 2 * m = n ^ 2 / m is bounded by
c * exp (19 a M ^ 2) * exp (-(a / 2) * w ^ 2), an integrable Gaussian envelope. Measurability of the
parametric integral follows from joint measurability and `StronglyMeasurable.integral_prod_right'`.
-/

open MeasureTheory in
open OMA.S_mo_167476 in
theorem OMA.solution : type_of% @OMA.S_mo_167476.main := by
  intro ν _ M a c ha hc hM
  have hncont : Continuous (fun p : ℝ × ℝ => noise a c (p.1 - p.2)) := by
    unfold noise
    fun_prop
  have hm_meas : Measurable (marginal ν a c) := by
    have h : StronglyMeasurable (fun w => ∫ x, noise a c (w - x) ∂ν) :=
      hncont.stronglyMeasurable.integral_prod_right'
    exact h.measurable
  have hint : ∀ w, Integrable (fun x => noise a c (w - x)) ν := by
    intro w
    refine Integrable.mono' (integrable_const c)
      (Continuous.aestronglyMeasurable (by unfold noise; fun_prop)) (ae_of_all _ fun x => ?_)
    unfold noise
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr ?_)
    have := mul_nonneg ha.le (sq_nonneg (w - x))
    linarith
  have hlow : ∀ w, c * Real.exp (-(a * (|w| + M) ^ 2)) ≤ marginal ν a c w := by
    intro w
    calc c * Real.exp (-(a * (|w| + M) ^ 2))
        = ∫ _x, c * Real.exp (-(a * (|w| + M) ^ 2)) ∂ν := by simp
      _ ≤ ∫ x, noise a c (w - x) ∂ν := by
        refine integral_mono_ae (integrable_const _) (hint w) ?_
        filter_upwards [hM] with x hx
        unfold noise
        have hx' := abs_le.mp hx
        have hw1 := neg_abs_le w
        have hw2 := le_abs_self w
        have h1 : |w - x| ≤ |w| + M := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : (w - x) ^ 2 ≤ (|w| + M) ^ 2 := by
          rw [← sq_abs (w - x)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h2 ha.le))) hc.le
  set K : ℝ := c * Real.exp (19 * a * M ^ 2) with hK
  have hbound : ∀ w, ∀ᵐ x ∂ν, ‖(noise a c (w - x) / marginal ν a c w) ^ 2 * marginal ν a c w‖
      ≤ K * Real.exp (-(a / 2) * w ^ 2) := by
    intro w
    filter_upwards [hM] with x hx
    have hLpos : 0 < c * Real.exp (-(a * (|w| + M) ^ 2)) := by positivity
    have hmpos : 0 < marginal ν a c w := hLpos.trans_le (hlow w)
    have heq : (noise a c (w - x) / marginal ν a c w) ^ 2 * marginal ν a c w
        = noise a c (w - x) ^ 2 / marginal ν a c w := by
      rw [div_pow, sq (marginal ν a c w), ← div_div, div_mul_cancel₀ _ hmpos.ne']
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (div_le_div_of_nonneg_left (sq_nonneg _) hLpos (hlow w)).trans ?_
    rw [div_le_iff₀ hLpos]
    have hn : noise a c (w - x) ^ 2
        = c ^ 2 * Real.exp (-(a * (w - x) ^ 2) + -(a * (w - x) ^ 2)) := by
      unfold noise
      rw [Real.exp_add]
      ring
    have hr : K * Real.exp (-(a / 2) * w ^ 2) * (c * Real.exp (-(a * (|w| + M) ^ 2)))
        = c ^ 2 * Real.exp (19 * a * M ^ 2 + -(a / 2) * w ^ 2 + -(a * (|w| + M) ^ 2)) := by
      rw [hK, Real.exp_add, Real.exp_add]
      ring
    rw [hn, hr]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg c)
    have hwx : w * x ≤ |w| * M := by
      calc w * x ≤ |w * x| := le_abs_self _
        _ = |w| * |x| := abs_mul w x
        _ ≤ |w| * M := mul_le_mul_of_nonneg_left hx (abs_nonneg w)
    have h1 := mul_nonneg ha.le (sq_nonneg (|w| - 6 * M))
    have h2 := mul_le_mul_of_nonneg_left hwx ha.le
    have h3 := mul_nonneg ha.le (sq_nonneg x)
    have h4 : a * |w| ^ 2 = a * w ^ 2 := by rw [sq_abs]
    nlinarith [h1, h2, h3, h4]
  have hFmeas : StronglyMeasurable (fun p : ℝ × ℝ =>
      (noise a c (p.1 - p.2) / marginal ν a c p.1) ^ 2 * marginal ν a c p.1) :=
    (((hncont.measurable.div (hm_meas.comp measurable_fst)).pow_const 2).mul
      (hm_meas.comp measurable_fst)).stronglyMeasurable
  have hHmeas : StronglyMeasurable (fun w => ∫ x,
      (noise a c (w - x) / marginal ν a c w) ^ 2 * marginal ν a c w ∂ν) :=
    hFmeas.integral_prod_right'
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := a / 2) (by positivity)).const_mul K)
    hHmeas.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  exact (norm_integral_le_of_norm_le_const (hbound w)).trans_eq (by simp)
