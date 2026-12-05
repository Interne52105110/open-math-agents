import OMAStatements.S_mo_320492
import Mathlib

/-!
Part 1: the readout map c ↦ ∑ c i • φ i into L² is injective (linear independence), hence
antilipschitz on the finite-dimensional coefficient space; the gradient difference is bounded
pointwise by ‖v - z‖ * ∑ ‖∇φ i‖, which is square integrable.
Part 2: a ReLU network is x ↦ A x on (0,∞) and x ↦ B x on (-∞,0); both integrals split along
the two half-lines, giving a² P₊ + b² P₋ and a² M₊ + b² M₋.
Part 3: with C = ∫ cos(2wx) = Re charFun = exp(-2w²) ≥ 0 we get ∫ sin² ≤ 1/2 ≤ ∫ cos²,
and w = |K| + 1 works.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_320492.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n r μ _ σ w φ hd hφ hg hli
    have hcoe : ∀ (c : Fin r → ℝ) (s : Finset (Fin r)),
        (⇑(∑ i ∈ s, c i • (hφ i).toLp (φ i)) : OMA.S_mo_320492.Input n → ℝ) =ᵐ[μ]
          fun x => ∑ i ∈ s, c i * φ i x := by
      intro c s
      refine Finset.induction_on s ?_ ?_
      · simp only [Finset.sum_empty]
        exact Lp.coeFn_zero _ _ _
      · intro i s hi ih
        simp only [Finset.sum_insert hi]
        filter_upwards [Lp.coeFn_add (c i • (hφ i).toLp (φ i)) (∑ j ∈ s, c j • (hφ j).toLp (φ j)),
          Lp.coeFn_smul (c i) ((hφ i).toLp (φ i)), (hφ i).coeFn_toLp, ih] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
    have hn : ∀ c : Fin r → ℝ, ‖∑ i, c i • (hφ i).toLp (φ i)‖ ^ 2 =
        ∫ x, (∑ i, c i * φ i x) ^ 2 ∂μ := by
      intro c
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hcoe c Finset.univ] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hker : LinearMap.ker (Fintype.linearCombination ℝ (fun i => (hφ i).toLp (φ i))) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      funext i
      rw [Fintype.linearCombination_apply] at hc
      exact (Fintype.linearIndependent_iff.1 hli) c hc i
    obtain ⟨C, _, hC⟩ := LinearMap.exists_antilipschitzWith _ hker
    have hpt : ∀ x, (∀ i, DifferentiableAt ℝ (φ i) x) → ∀ v z : Fin r → ℝ,
        ‖gradient (OMA.S_mo_320492.readout φ v) x - gradient (OMA.S_mo_320492.readout φ z) x‖ ≤
          ‖v - z‖ * ∑ i, ‖gradient (φ i) x‖ := by
      intro x hx v z
      have hF : ∀ u : Fin r → ℝ, HasFDerivAt (OMA.S_mo_320492.readout φ u)
          (∑ i, u i • fderiv ℝ (φ i) x) x := fun u =>
        HasFDerivAt.fun_sum (A := fun i y => u i * φ i y)
          (fun i _ => (hx i).hasFDerivAt.const_mul (u i))
      rw [gradient, gradient, (hF v).fderiv, (hF z).fderiv, ← map_sub,
        LinearIsometryEquiv.norm_map, ← Finset.sum_sub_distrib]
      calc ‖∑ i, (v i • fderiv ℝ (φ i) x - z i • fderiv ℝ (φ i) x)‖
          ≤ ∑ i, ‖v i • fderiv ℝ (φ i) x - z i • fderiv ℝ (φ i) x‖ := norm_sum_le _ _
        _ = ∑ i, |v i - z i| * ‖gradient (φ i) x‖ := Finset.sum_congr rfl fun i _ => by
            rw [← sub_smul, norm_smul, Real.norm_eq_abs, gradient, LinearIsometryEquiv.norm_map]
        _ ≤ ∑ i, ‖v - z‖ * ‖gradient (φ i) x‖ := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (by simpa using norm_le_pi_norm (v - z) i) (norm_nonneg _)
        _ = ‖v - z‖ * ∑ i, ‖gradient (φ i) x‖ := (Finset.mul_sum _ _ _).symm
    have hG : MemLp (fun x => ∑ i, ‖gradient (φ i) x‖) 2 μ :=
      memLp_finsetSum _ fun i _ => (hg i).norm
    refine ⟨(C : ℝ) ^ 2 * ∫ x, (∑ i, ‖gradient (φ i) x‖) ^ 2 ∂μ,
      mul_nonneg (sq_nonneg _) (integral_nonneg fun x => sq_nonneg _), fun v z => ?_⟩
    have h1 : (∫ x, ‖gradient (OMA.S_mo_320492.readout φ v) x -
        gradient (OMA.S_mo_320492.readout φ z) x‖ ^ 2 ∂μ) ≤
        ∫ x, ‖v - z‖ ^ 2 * (∑ i, ‖gradient (φ i) x‖) ^ 2 ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
        (hG.integrable_sq.const_mul _) ?_
      filter_upwards [ae_all_iff.2 hd] with x hx
      exact (pow_le_pow_left₀ (norm_nonneg _) (hpt x hx v z) 2).trans_eq (mul_pow _ _ 2)
    rw [integral_const_mul] at h1
    have h2 := hC.le_mul_norm (map_zero _) (v - z)
    rw [Fintype.linearCombination_apply] at h2
    have h3 : ‖∑ i, (v - z) i • (hφ i).toLp (φ i)‖ ^ 2 =
        ∫ x, (OMA.S_mo_320492.readout φ v x - OMA.S_mo_320492.readout φ z x) ^ 2 ∂μ := by
      rw [hn]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, OMA.S_mo_320492.readout]
    have hA : 0 ≤ ∫ x, (∑ i, ‖gradient (φ i) x‖) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    calc _ ≤ ‖v - z‖ ^ 2 * ∫ x, (∑ i, ‖gradient (φ i) x‖) ^ 2 ∂μ := h1
      _ ≤ ((C : ℝ) * ‖∑ i, (v - z) i • (hφ i).toLp (φ i)‖) ^ 2 *
          ∫ x, (∑ i, ‖gradient (φ i) x‖) ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) hA
      _ = _ := by rw [mul_pow, h3]; ring
  · intro μ _ _ h0 hx2 K
    have hae : ∀ᵐ x ∂μ, x ≠ 0 := by
      filter_upwards [(measure_eq_zero_iff_ae_notMem).1 h0] with x hx
      exact hx
    have hder : ∀ (f : ℝ → ℝ) (c x : ℝ), 0 < x → (∀ y, 0 < y → f y = c * y) → deriv f x = c := by
      intro f c x hx hf
      have he : f =ᶠ[nhds x] fun y => c * y := Filter.eventually_of_mem (Ioi_mem_nhds hx) hf
      rw [he.deriv_eq, ((hasDerivAt_id' x).const_mul c).deriv, mul_one]
    have hder' : ∀ (f : ℝ → ℝ) (c x : ℝ), x < 0 → (∀ y, y < 0 → f y = c * y) → deriv f x = c := by
      intro f c x hx hf
      have he : f =ᶠ[nhds x] fun y => c * y := Filter.eventually_of_mem (Iio_mem_nhds hx) hf
      rw [he.deriv_eq, ((hasDerivAt_id' x).const_mul c).deriv, mul_one]
    have hrelu : ∀ f, OMA.S_mo_320492.ScalarReLU f →
        (∀ y, 0 < y → f y = f 1 * y) ∧ (∀ y, y < 0 → f y = -f (-1) * y) := by
      rintro f ⟨r, v, w, hf⟩
      have hp : ∀ y, 0 < y → f y = (∑ i, v i * max (w i) 0) * y := by
        intro y hy
        rw [hf, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases le_total (w i) 0 with h | h
        · rw [max_eq_right h, max_eq_right (show w i * y ≤ 0 by nlinarith)]; ring
        · rw [max_eq_left h, max_eq_left (show 0 ≤ w i * y by nlinarith)]; ring
      have hn : ∀ y, y < 0 → f y = (∑ i, v i * max (-w i) 0) * (-y) := by
        intro y hy
        rw [hf, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases le_total (w i) 0 with h | h
        · rw [max_eq_left (show 0 ≤ w i * y by nlinarith),
            max_eq_left (show (0:ℝ) ≤ -w i by linarith)]; ring
        · rw [max_eq_right (show w i * y ≤ 0 by nlinarith),
            max_eq_right (show -w i ≤ 0 by linarith)]; ring
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [hp y hy, hp 1 one_pos, mul_one]
      · rw [hn y hy, hn (-1) (by norm_num)]; ring
    have key : ∀ f g, OMA.S_mo_320492.ScalarReLU f → OMA.S_mo_320492.ScalarReLU g →
        (∫ x, (deriv f x - deriv g x) ^ 2 ∂μ) = OMA.S_mo_320492.plusMass μ * (f 1 - g 1) ^ 2 +
          OMA.S_mo_320492.minusMass μ * (g (-1) - f (-1)) ^ 2 ∧
        (∫ x, (f x - g x) ^ 2 ∂μ) = (f 1 - g 1) ^ 2 * OMA.S_mo_320492.plusMoment μ +
          (g (-1) - f (-1)) ^ 2 * OMA.S_mo_320492.minusMoment μ := by
      intro f g hf hg
      obtain ⟨hfp, hfn⟩ := hrelu f hf
      obtain ⟨hgp, hgn⟩ := hrelu g hg
      unfold OMA.S_mo_320492.plusMass OMA.S_mo_320492.minusMass OMA.S_mo_320492.plusMoment
        OMA.S_mo_320492.minusMoment
      have e1 : (fun x => (deriv f x - deriv g x) ^ 2) =ᵐ[μ] fun x =>
          (Set.Ioi 0).indicator (fun _ => (f 1 - g 1) ^ 2) x +
            (Set.Iio 0).indicator (fun _ => (g (-1) - f (-1)) ^ 2) x := by
        filter_upwards [hae] with x hx
        rcases hx.lt_or_gt with h | h
        · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (0:ℝ) from not_lt.2 h.le),
            Set.indicator_of_mem (show x ∈ Set.Iio (0:ℝ) from h), hder' f _ x h hfn,
            hder' g _ x h hgn]
          ring
        · rw [Set.indicator_of_mem (show x ∈ Set.Ioi (0:ℝ) from h),
            Set.indicator_of_notMem (show x ∉ Set.Iio (0:ℝ) from not_lt.2 h.le),
            hder f _ x h hfp, hder g _ x h hgp]
          ring
      have e2 : (fun x => (f x - g x) ^ 2) =ᵐ[μ] fun x =>
          (Set.Ioi 0).indicator (fun x => (f 1 - g 1) ^ 2 * x ^ 2) x +
            (Set.Iio 0).indicator (fun x => (g (-1) - f (-1)) ^ 2 * x ^ 2) x := by
        filter_upwards [hae] with x hx
        rcases hx.lt_or_gt with h | h
        · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (0:ℝ) from not_lt.2 h.le),
            Set.indicator_of_mem (show x ∈ Set.Iio (0:ℝ) from h), hfn x h, hgn x h]
          ring
        · rw [Set.indicator_of_mem (show x ∈ Set.Ioi (0:ℝ) from h),
            Set.indicator_of_notMem (show x ∉ Set.Iio (0:ℝ) from not_lt.2 h.le),
            hfp x h, hgp x h]
          ring
      refine ⟨?_, ?_⟩
      · rw [integral_congr_ae e1, integral_add ((integrable_const _).indicator measurableSet_Ioi)
          ((integrable_const _).indicator measurableSet_Iio),
          integral_indicator_const _ measurableSet_Ioi, integral_indicator_const _ measurableSet_Iio,
          smul_eq_mul, smul_eq_mul]
      · rw [integral_congr_ae e2, integral_add ((hx2.const_mul _).indicator measurableSet_Ioi)
          ((hx2.const_mul _).indicator measurableSet_Iio),
          integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iio,
          integral_const_mul, integral_const_mul]
    have hMp : 0 < OMA.S_mo_320492.plusMoment μ := by
      unfold OMA.S_mo_320492.plusMoment
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg x)
        hx2.integrableOn]
      exact lt_of_lt_of_le (isOpen_Ioi.measure_pos μ Set.nonempty_Ioi)
        (measure_mono fun x hx => ⟨pow_ne_zero 2 (show (0:ℝ) < x from hx).ne', hx⟩)
    have hMm : 0 < OMA.S_mo_320492.minusMoment μ := by
      unfold OMA.S_mo_320492.minusMoment
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg x)
        hx2.integrableOn]
      exact lt_of_lt_of_le (isOpen_Iio.measure_pos μ Set.nonempty_Iio)
        (measure_mono fun x hx => ⟨pow_ne_zero 2 (show x < (0:ℝ) from hx).ne, hx⟩)
    have hR1 : OMA.S_mo_320492.ScalarReLU (fun x => max x 0) :=
      ⟨1, fun _ => 1, fun _ => 1, by funext x; simp⟩
    have hR2 : OMA.S_mo_320492.ScalarReLU (fun x => max (-x) 0) :=
      ⟨1, fun _ => 1, fun _ => -1, by funext x; simp⟩
    have hR0 : OMA.S_mo_320492.ScalarReLU (fun _ => 0) :=
      ⟨0, fun _ => 0, fun _ => 0, by funext x; simp⟩
    unfold OMA.S_mo_320492.ScalarBound
    constructor
    · intro hK
      have k1 := hK _ _ hR1 hR0
      rw [(key _ _ hR1 hR0).1, (key _ _ hR1 hR0).2] at k1
      have k2 := hK _ _ hR2 hR0
      rw [(key _ _ hR2 hR0).1, (key _ _ hR2 hR0).2] at k2
      norm_num at k1 k2
      exact max_le ((div_le_iff₀ hMp).2 (by linarith)) ((div_le_iff₀ hMm).2 (by linarith))
    · intro hK f g hf hg
      have hp := (div_le_iff₀ hMp).1 (le_trans (le_max_left _ _) hK)
      have hm := (div_le_iff₀ hMm).1 (le_trans (le_max_right _ _) hK)
      rw [(key f g hf hg).1, (key f g hf hg).2]
      nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (f 1 - g 1)),
        mul_le_mul_of_nonneg_left hm (sq_nonneg (g (-1) - f (-1)))]
  · intro K
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = |K| + 1 := ⟨_, rfl⟩
    refine ⟨w, ?_⟩
    have hbd : ∀ f : ℝ → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
        Integrable f (ProbabilityTheory.gaussianReal 0 1) := fun f hf hb =>
      Integrable.of_bound hf.aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
    have hs : Integrable (fun x : ℝ => Real.sin (w * x) ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
      hbd _ (by fun_prop) fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _
    have hc : Integrable (fun x : ℝ => Real.cos (w * x) ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
      hbd _ (by fun_prop) fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact Real.cos_sq_le_one _
    have hsum : (∫ x, Real.sin (w * x) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) +
        ∫ x, Real.cos (w * x) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 1 := by
      rw [← integral_add hs hc]
      simp
    have hdiff : (∫ x, Real.cos (w * x) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) -
        ∫ x, Real.sin (w * x) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 =
        ∫ x, Real.cos (2 * w * x) ∂ProbabilityTheory.gaussianReal 0 1 := by
      rw [← integral_sub hc hs]
      congr 1
      funext x
      rw [mul_assoc, Real.cos_two_mul]
      have := Real.sin_sq_add_cos_sq (w * x)
      linarith
    have hcf : ∫ x, Real.cos (2 * w * x) ∂ProbabilityTheory.gaussianReal 0 1 =
        (charFun (ProbabilityTheory.gaussianReal 0 1) (2 * w)).re := by
      rw [charFun_apply_real]
      have hfun : (fun x : ℝ => Complex.exp (↑(2 * w) * ↑x * Complex.I)) =
          fun x => Complex.exp (↑(2 * w * x) * Complex.I) := by
        funext x
        simp only [Complex.ofReal_mul]
      rw [hfun]
      have hint : Integrable (fun x : ℝ => Complex.exp (↑(2 * w * x) * Complex.I))
          (ProbabilityTheory.gaussianReal 0 1) :=
        Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
          (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
      have := integral_re hint
      simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at this
      exact this
    have hC : 0 ≤ ∫ x, Real.cos (2 * w * x) ∂ProbabilityTheory.gaussianReal 0 1 := by
      rw [hcf, ProbabilityTheory.charFun_gaussianReal, Complex.exp_re]
      exact mul_nonneg (Real.exp_pos _).le (by simp [pow_two])
    have hd : (fun x => (deriv (fun y : ℝ => Real.sin (w * y)) x) ^ 2) =
        fun x => w ^ 2 * Real.cos (w * x) ^ 2 := by
      funext x
      rw [(((hasDerivAt_id' x).const_mul w).sin).deriv]
      ring
    have hS0 : 0 ≤ ∫ x, Real.sin (w * x) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 :=
      integral_nonneg fun x => sq_nonneg _
    rw [hd, integral_const_mul]
    have hK : K * (∫ x, Real.sin (w * x) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) ≤
        |K| * ∫ x, Real.sin (w * x) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 :=
      mul_le_mul_of_nonneg_right (le_abs_self K) hS0
    have hw1 : 1 ≤ w := by rw [hw]; linarith [abs_nonneg K]
    have h1 : 0 ≤ (w ^ 2 - w) * ∫ x, Real.cos (w * x) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 :=
      mul_nonneg (by nlinarith) (by linarith)
    have h2 : 0 ≤ |K| * ((∫ x, Real.cos (w * x) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) -
        ∫ x, Real.sin (w * x) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) :=
      mul_nonneg (abs_nonneg K) (by linarith)
    subst hw
    nlinarith
