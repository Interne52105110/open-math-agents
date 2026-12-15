import OMAStatements.S_mo_491146
import Mathlib

/-!
Parametrize the unit square by radius and angle. The angle shift by π
negates both coordinates, preserving volume and the radial density.
Factor the resulting density to compute the marginal.
-/

open OMA.S_mo_491146 Real Set MeasureTheory ProbabilityTheory in
open scoped ENNReal Real in
theorem OMA.solution : type_of% @OMA.S_mo_491146.main := by
  have hm : Measurable boxMuller := by unfold boxMuller; fun_prop
  suffices H : (uniform01.prod uniform01).map boxMuller = stdGaussian2D by
    refine ⟨H, ?_⟩
    have hg : stdGaussian1D = gaussianReal 0 1 := by
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
      simp [stdGaussian1D, gaussianPDF_def, gaussianPDFReal]
    have hprod : stdGaussian2D = stdGaussian1D.prod stdGaussian1D := by
      unfold stdGaussian1D stdGaussian2D
      rw [prod_withDensity (by fun_prop) (by fun_prop)]
      apply congrArg (Measure.withDensity (volume : Measure (ℝ × ℝ)))
      funext z
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, ← sq, Real.sq_sqrt (by positivity)]
      ring_nf
    change Measure.map (Prod.snd ∘ boxMuller) _ = _
    rw [← Measure.map_map measurable_snd hm, H, hprod, hg, Measure.map_snd_prod,
      measure_univ, one_smul]
  let F : ℝ × ℝ → ℝ × ℝ := fun z => (exp (-(z.1^2) / 2), (z.2 + π) / (2 * π))
  let D := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hp : 0 < 2 * π := by positivity
  have image : F '' polarCoord.target = D := by
    ext z
    constructor
    · rintro ⟨⟨r,t⟩, ⟨hr,ht⟩, rfl⟩
      change 0 < r at hr
      change -π < t ∧ t < π at ht
      exact ⟨⟨exp_pos _, exp_lt_one_iff.mpr (by dsimp; nlinarith)⟩,
        div_pos (by dsimp; linarith) hp, (div_lt_one hp).mpr (by dsimp; linarith)⟩
    · rintro ⟨⟨hu,hu'⟩,hv,hv'⟩
      have hl := Real.log_neg hu hu'
      refine ⟨(√(-2 * log z.1), 2 * π * z.2 - π), ⟨Real.sqrt_pos.2 (by nlinarith),
        ?_, ?_⟩, ?_⟩
      · dsimp; nlinarith
      · dsimp; nlinarith
      · apply Prod.ext
        · dsimp [F]
          rw [Real.sq_sqrt (by nlinarith), show -(-2 * log z.1) / 2 = log z.1 by ring,
            Real.exp_log hu]
        · dsimp [F]
          rw [sub_add_cancel, mul_div_cancel_left₀ _ hp.ne']
  have inj : InjOn F polarCoord.target := by
    intro x hx y hy he
    have hx' : 0 < x.1 := hx.1
    have hy' : 0 < y.1 := hy.1
    have h := Real.exp_injective (congrArg Prod.fst he : exp (-(x.1^2)/2) = exp (-(y.1^2)/2))
    have k := (div_left_inj' hp.ne').mp
      (congrArg Prod.snd he : (x.2 + π) / (2 * π) = (y.2 + π) / (2 * π))
    exact Prod.ext (by nlinarith) (by linarith)
  let J := fun z : ℝ × ℝ =>
    (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      !![exp (-(z.1^2)/2) * (-z.1), 0; 0, (2 * π)⁻¹]).toContinuousLinearMap
  have der (z : ℝ × ℝ) : HasFDerivAt F (J z) z := by
    have a : HasDerivAt (fun r : ℝ => exp (-(r^2)/2))
        (exp (-(z.1^2)/2) * (-z.1)) z.1 := by
      convert! ((((hasDerivAt_id' z.1).pow 2).neg.div_const 2).exp) using 1
      simp only [Pi.neg_apply, Pi.pow_apply]
      ring
    have b : HasDerivAt (fun t : ℝ => (t + π) / (2 * π)) ((2 * π)⁻¹) z.2 := by
      simpa only [one_div] using ((hasDerivAt_id' z.2).add_const π).div_const (2 * π)
    dsimp [J]
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    convert! HasFDerivAt.prodMk (𝕜 := ℝ) (a.comp_hasFDerivAt (𝕜 := ℝ) z hasFDerivAt_fst)
      (b.comp_hasFDerivAt (𝕜 := ℝ) z hasFDerivAt_snd) using 2 <;> simp
    exact neg_smul (Real.exp (-(z.1^2)/2) * z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  ext s hs
  let g : ℝ × ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((2 * π)⁻¹ * exp (-(x.1^2+x.2^2)/2))
  rw [Measure.map_apply hm hs, stdGaussian2D, withDensity_apply _ hs, uniform01,
    Measure.prod_restrict]
  change (volume.restrict D) (boxMuller ⁻¹' s) = ∫⁻ x in s, g x
  rw [← lintegral_indicator_one (hm hs), ← image,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume polarCoord.open_target.measurableSet
      (fun z _ => (der z).hasFDerivWithinAt) inj,
    ← lintegral_indicator hs, ← lintegral_neg_eq_self (s.indicator g), ← lintegral_comp_polarCoord_symm]
  apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
  intro z hz
  have hr : 0 < z.1 := hz.1
  have eq : boxMuller (F z) = -polarCoord.symm z := by
    have h : -2 * (-(z.1^2)/2) = z.1^2 := by ring
    simp [boxMuller, F, Real.log_exp, h, Real.sqrt_sq hr.le, mul_div_cancel₀ _ hp.ne',
      Real.cos_add_pi, Real.sin_add_pi, polarCoord_symm_apply]
  dsimp only
  by_cases h : -polarCoord.symm z ∈ s
  · rw [indicator_of_mem (show F z ∈ boxMuller ⁻¹' s by rw [mem_preimage, eq]; exact h),
      indicator_of_mem h, Pi.one_apply, mul_one, smul_eq_mul]
    unfold g
    rw [← ENNReal.ofReal_mul hr.le]
    congr 1
    simp only [J, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
      Matrix.det_fin_two_of, mul_zero, sub_zero, polarCoord_symm_apply, Prod.fst_neg,
      Prod.snd_neg, neg_sq, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_neg, abs_of_pos hr,
      abs_of_pos (inv_pos.mpr hp)]
    ring
  · rw [indicator_of_notMem (show F z ∉ boxMuller ⁻¹' s by rw [mem_preimage, eq]; exact h),
      indicator_of_notMem h, mul_zero, smul_zero]
