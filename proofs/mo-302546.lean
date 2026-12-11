import OMAStatements.S_mo_302546
import Mathlib

/-!
Write `h = d_1 u^1 - cos(2 pi x_2)` and `c = cos(2 pi x_2)`.  By Fubini and the fundamental
theorem of calculus in the first variable (`u` vanishes at `x_1 = 0` and `x_1 = 1`), the
integral of `h * c` over the unit square is `-(integral of cos^2) = -1/2`.  Since `|c| ≤ 1`
this gives `1/2 ≤ ‖h‖_{L^1}`, and `‖h‖_{L^1} ≤ ‖h‖_{L^q}` on a probability space.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_302546.main := by
  intro q hq u hu _ hsupp
  have hSmeas : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hprob : IsProbabilityMeasure
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    simp
  have hgc : Continuous (fun x : ℝ × ℝ => (fderiv ℝ u x (1, 0)).1) :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).fst
  have hcc : Continuous (fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.2)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_snd)
  have hhc : Continuous
      (fun x : ℝ × ℝ => (fderiv ℝ u x (1, 0)).1 - Real.cos (2 * Real.pi * x.2)) :=
    hgc.sub hcc
  have hintC : ∀ φ : ℝ × ℝ → ℝ, Continuous φ → Integrable φ
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
    intro φ hφ
    have h1 : IntegrableOn φ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
      hφ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact h1.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hzero : ∀ p : ℝ × ℝ, p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 → u p = 0 := by
    intro p hp
    by_contra hne
    exact hp (hsupp (subset_tsupport u (Function.mem_support.mpr hne)))
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hcos : ∫ y in (0 : ℝ)..1, Real.cos (2 * Real.pi * y) ^ 2 = 1 / 2 := by
    have h0 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun x => Real.cos x ^ 2) hpi
    rw [h0, integral_cos_sq]
    simp only [mul_zero, mul_one, sub_zero, zero_add, Real.cos_two_pi, Real.sin_two_pi,
      Real.sin_zero, smul_eq_mul]
    rw [← mul_div_assoc, inv_mul_cancel₀ hpi]
  have hinner : ∀ y : ℝ, ∫ x in Set.Ioo (0 : ℝ) 1,
      ((fderiv ℝ u (x, y) (1, 0)).1 - Real.cos (2 * Real.pi * y)) * Real.cos (2 * Real.pi * y) =
      -(Real.cos (2 * Real.pi * y) ^ 2) := by
    intro y
    have hgy : Continuous (fun x : ℝ => (fderiv ℝ u (x, y) (1, 0)).1) :=
      hgc.comp (continuous_id.prodMk continuous_const)
    have hftc : ∫ x in (0 : ℝ)..1, (fderiv ℝ u (x, y) (1, 0)).1 = (u (1, y)).1 - (u (0, y)).1 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (u (x, y)).1)
      · intro x _
        have hd : HasFDerivAt u (fderiv ℝ u (x, y)) (x, y) :=
          (hu.differentiable one_ne_zero (x, y)).hasFDerivAt
        have hp : HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : ℝ)) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
        exact hd.fst.comp_hasDerivAt x hp
      · exact hgy.intervalIntegrable 0 1
    have h1 : u (1, y) = 0 := hzero (1, y) (by simp)
    have h0 : u (0, y) = 0 := hzero (0, y) (by simp)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (hgy.intervalIntegrable 0 1) intervalIntegrable_const,
      hftc, h1, h0, intervalIntegral.integral_const]
    simp only [Prod.fst_zero, sub_zero, one_smul, zero_sub]
    ring
  have hval : ∫ x, ((fderiv ℝ u x (1, 0)).1 - Real.cos (2 * Real.pi * x.2)) *
        Real.cos (2 * Real.pi * x.2)
        ∂((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) =
      -(1 / 2) := by
    have hI : Integrable (fun x : ℝ × ℝ =>
        ((fderiv ℝ u x (1, 0)).1 - Real.cos (2 * Real.pi * x.2)) * Real.cos (2 * Real.pi * x.2))
        ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
      hintC _ (hhc.mul hcc)
    rw [hSmeas] at hI ⊢
    rw [integral_prod_symm _ hI]
    simp only [hinner]
    rw [integral_neg, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, hcos]
  have hL1 : (1 : ℝ) / 2 ≤ ∫ x, ‖(fderiv ℝ u x (1, 0)).1 - Real.cos (2 * Real.pi * x.2)‖
      ∂((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
    have hneg : ∫ x, -(((fderiv ℝ u x (1, 0)).1 - Real.cos (2 * Real.pi * x.2)) *
        Real.cos (2 * Real.pi * x.2))
        ∂((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) =
        1 / 2 := by
      rw [integral_neg, hval, neg_neg]
    rw [← hneg]
    apply integral_mono (hintC _ (hhc.mul hcc).neg) (hintC _ hhc.norm)
    intro x
    have h1 := neg_le_abs (((fderiv ℝ u x (1, 0)).1 - Real.cos (2 * Real.pi * x.2)) *
        Real.cos (2 * Real.pi * x.2))
    have h2 := mul_le_of_le_one_right
      (abs_nonneg ((fderiv ℝ u x (1, 0)).1 - Real.cos (2 * Real.pi * x.2)))
      (Real.abs_cos_le_one (2 * Real.pi * x.2))
    rw [← abs_mul] at h2
    exact h1.trans (h2.trans_eq (Real.norm_eq_abs _).symm)
  calc ENNReal.ofReal (1 / 2)
      ≤ ENNReal.ofReal (∫ x, ‖(fderiv ℝ u x (1, 0)).1 - Real.cos (2 * Real.pi * x.2)‖
          ∂((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))) :=
        ENNReal.ofReal_le_ofReal hL1
    _ = eLpNorm (fun x : ℝ × ℝ => (fderiv ℝ u x (1, 0)).1 - Real.cos (2 * Real.pi * x.2)) 1
          ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
        rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_norm_eq_lintegral_enorm (hintC _ hhc)]
    _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le hq (hintC _ hhc).aestronglyMeasurable
