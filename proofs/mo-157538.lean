import OMAStatements.S_mo_157538
import Mathlib

/-!
Factor the plane integral into translated one-dimensional Gaussians.
The entropy maximum occurs at zero offset. Dilation cancels the scale
factor, and the curvature estimate at times approaching zero forces flatness.
-/

open OMA.S_mo_157538 MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_157538.main := by
  have hn (a : ℝ) (ha : 0 < a) (n : ℕ) :
      a ^ (-(n : ℝ) / 2) = ((Real.sqrt a) ^ n)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ha.le, ← Real.rpow_neg ha.le]
    congr 1
    ring
  have hp (n : ℕ) (y : Fin n → ℝ) (d t : ℝ) (ht : 0 < t) :
      planeGaussianFunctional n y d t = Real.exp (-d ^ 2 / (4 * t)) := by
    let b := (4 * t)⁻¹
    let f := fun i : Fin n => fun z : ℝ => Real.exp (-b * (z - y i) ^ 2)
    have hf (i : Fin n) : (∫ z, f i z) = Real.sqrt (4 * Real.pi * t) := by
      unfold f
      rw [integral_sub_right_eq_self (fun z : ℝ => Real.exp (-b * z ^ 2)) (y i),
        integral_gaussian]
      unfold b
      rw [div_inv_eq_mul, show Real.pi * (4 * t) = 4 * Real.pi * t by ring]
    have he (x : Fin n → ℝ) :
        Real.exp (-((∑ i, (x i - y i) ^ 2) + d ^ 2) / (4 * t)) =
        (∏ i, f i (x i)) * Real.exp (-d ^ 2 / (4 * t)) := by
      unfold f
      rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
      unfold b
      congr 1
      ring
    unfold planeGaussianFunctional
    simp_rw [he]
    rw [integral_mul_const, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n => ℝ) f]
    simp_rw [hf]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn _ (by positivity),
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro n
    unfold planeEntropy iSup
    apply IsGreatest.csSup_eq
    constructor
    · exact ⟨(0, 0, ⟨1, one_pos⟩), by simp [hp]⟩
    · rintro _ ⟨⟨y, d, t, ht⟩, rfl⟩
      change planeGaussianFunctional n y d t ≤ 1
      rw [hp n y d t ht, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  · intro n μ s y t hs ht
    have he (x : Fin (n + 1) → ℝ) :
        -(∑ i, (s * x i - s * y i) ^ 2) / (4 * (s ^ 2 * t)) =
        -(∑ i, (x i - y i) ^ 2) / (4 * t) := by
      simp_rw [← mul_sub, mul_pow]
      rw [← Finset.mul_sum, div_eq_div_iff (by positivity) (by positivity)]
      ring
    unfold gaussianFunctional dilateMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      integral_map]
    case hφ =>
      apply Continuous.aemeasurable
      fun_prop
    case hfm =>
      apply Continuous.aestronglyMeasurable
      fun_prop
    simp_rw [he]
    rw [hn _ (by positivity), hn _ (by positivity),
      show 4 * Real.pi * (s ^ 2 * t) = s ^ 2 * (4 * Real.pi * t) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le, mul_pow, mul_inv_rev,
      mul_assoc, ← mul_assoc (s ^ n)⁻¹, inv_mul_cancel₀ (by positivity), one_mul]
  · rintro n A hA ⟨R, δ, C, hR, hδ, _, h⟩ x
    refine le_antisymm ?_ (hA x)
    by_contra! hpos
    have hsmall (f : ℝ → ℝ) (hf : Continuous f) (hf0 : f 0 = 0)
        (a : ℝ) (ha : 0 < a) : ∀ᶠ u in 𝓝 (0 : ℝ), f u < a :=
      hf.continuousAt.eventually (gt_mem_nhds (show f 0 < a by rw [hf0]; exact ha))
    have ev : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 < δ ∧
        (∑ i, (u * x i) ^ 2) < R ^ 2 ∧ u * C < A x :=
      (hsmall (fun u => u ^ 2) (by fun_prop) (by simp) _ hδ).and
        ((hsmall (fun u => ∑ i, (u * x i) ^ 2) (by fun_prop) (by simp) _
          (by positivity)).and (hsmall (fun u => u * C) (by fun_prop) (by simp) _ hpos))
    obtain ⟨u, ⟨hu, hr, hc⟩, hu0⟩ :=
      ((ev.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ _)).and
        self_mem_nhdsWithin).exists
    change 0 < u at hu0
    have hb := h (-(u ^ 2)) (neg_lt_neg hu) (neg_lt_zero.mpr (sq_pos_of_pos hu0)) x
    rw [neg_neg, Real.sqrt_sq hu0.le] at hb
    exact hc.not_ge ((inv_mul_le_iff₀ hu0).mp (hb hr))
