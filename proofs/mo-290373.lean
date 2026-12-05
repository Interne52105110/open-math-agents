import OMAStatements.S_mo_290373
import Mathlib

/-!
All functions are bounded and measurable on a probability space, hence integrable. M ≥ 1 since
1 = ∫ f ^ 2 ≤ M ^ 2. Pointwise f^2 + g^2 - 1 - (fg)^2 ≤ (f + g)^2 ≤ 2M |f + g|, so
2M ∫ |f + g| ≥ 1 - θ. Pointwise |f| ≤ (1 + f^2)/2, so ∫ |f| ≤ 1 and ∫ |g| ≤ 1.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_290373.main := by
  intro α _ μ _ f g M θ hM _ hθ1 hf hg hfM hgM hf2 hg2 hfg
  have hb : ∀ h : α → ℝ, Measurable h → ∀ C : ℝ, (∀ x, |h x| ≤ C) → Integrable h μ :=
    fun h hm C hC => Integrable.mono' (integrable_const C) hm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hfi2 : Integrable (fun x => f x ^ 2) μ := hb _ (hf.pow_const 2) (M ^ 2)
    (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfM x) 2)
  have hgi2 : Integrable (fun x => g x ^ 2) μ := hb _ (hg.pow_const 2) (M ^ 2)
    (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgM x) 2)
  have hfgi : Integrable (fun x => (f x * g x) ^ 2) μ := hb _ ((hf.mul hg).pow_const 2) ((M * M) ^ 2)
    (fun x => by
      rw [abs_pow, abs_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hfM x) (hgM x) (abs_nonneg _) hM.le) 2)
  have hfa : Integrable (fun x => |f x|) μ := hb _ (continuous_abs.measurable.comp hf) M
    (fun x => by rw [abs_abs]; exact hfM x)
  have hga : Integrable (fun x => |g x|) μ := hb _ (continuous_abs.measurable.comp hg) M
    (fun x => by rw [abs_abs]; exact hgM x)
  have hsa : Integrable (fun x => |f x + g x|) μ := hb _ (continuous_abs.measurable.comp (hf.add hg))
    (M + M) (fun x => by rw [abs_abs]; exact (abs_add_le _ _).trans (add_le_add (hfM x) (hgM x)))
  have hc1 : ∫ _ : α, (1 : ℝ) ∂μ = 1 := by simp
  have hcM : ∫ _ : α, M ^ 2 ∂μ = M ^ 2 := by simp
  -- M ≥ 1
  have hM1 : 1 ≤ M := by
    have h : ∫ x, f x ^ 2 ∂μ ≤ ∫ _ : α, M ^ 2 ∂μ := integral_mono hfi2 (integrable_const _)
      (fun x => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfM x) 2)
    rw [hf2, hcM] at h
    nlinarith
  -- lower bound on ∫ |f + g|
  have hA : Integrable (fun x => f x ^ 2 + g x ^ 2) μ := hfi2.add hgi2
  have hB : Integrable (fun x => f x ^ 2 + g x ^ 2 - 1) μ := hA.sub (integrable_const 1)
  have hlow : 1 - θ ≤ 2 * M * ∫ x, |f x + g x| ∂μ := by
    have h : ∫ x, (f x ^ 2 + g x ^ 2 - 1 - (f x * g x) ^ 2) ∂μ ≤ ∫ x, 2 * M * |f x + g x| ∂μ :=
      integral_mono (hB.sub hfgi) (hsa.const_mul (2 * M))
        (fun x => by
          have hbd := (abs_add_le (f x) (g x)).trans (add_le_add (hfM x) (hgM x))
          nlinarith [sq_nonneg (1 + f x * g x), sq_abs (f x + g x),
            mul_le_mul_of_nonneg_left hbd (abs_nonneg (f x + g x))])
    rw [integral_const_mul, integral_sub hB hfgi,
      integral_sub hA (integrable_const 1), integral_add hfi2 hgi2, hf2, hg2,
      hc1] at h
    linarith
  -- upper bounds on ∫ |f|, ∫ |g|
  have hF : ∫ x, |f x| ∂μ ≤ 1 := by
    have h : ∫ x, |f x| ∂μ ≤ ∫ x, (1 + f x ^ 2) / 2 ∂μ :=
      integral_mono hfa (((integrable_const 1).add hfi2).div_const 2)
        (fun x => by nlinarith [sq_abs (f x), sq_nonneg (|f x| - 1)])
    rw [integral_div, integral_add (integrable_const 1) hfi2, hf2, hc1] at h
    linarith
  have hG : ∫ x, |g x| ∂μ ≤ 1 := by
    have h : ∫ x, |g x| ∂μ ≤ ∫ x, (1 + g x ^ 2) / 2 ∂μ :=
      integral_mono hga (((integrable_const 1).add hgi2).div_const 2)
        (fun x => by nlinarith [sq_abs (g x), sq_nonneg (|g x| - 1)])
    rw [integral_div, integral_add (integrable_const 1) hgi2, hg2, hc1] at h
    linarith
  have hI : 0 ≤ ∫ x, |f x + g x| ∂μ := integral_nonneg fun x => abs_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hθ1.le) (sub_nonneg.2 (add_le_add hF hG)),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hM1) hM.le) hI]
