import OMAStatements.S_mo_134240
import Mathlib

/-!
Use rational renormalizers converging to the identity with derivatives bounded by one.
Compact support of the test function gives integrable bounds for both integrals.
-/

open OMA.S_mo_134240 MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_134240.main := by
  intro N B f g _ mf pf mg pg lf lg _ la lb hr ψ hψ
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let D (n : ℕ) (s : ℝ) := 1 + e n * s
  let b (n : ℕ) (s : ℝ) := s / D n s
  have he (n) : 0 < e n := by unfold e; positivity
  have hd (n) {s} (hs : 0 ≤ s) : 1 ≤ D n s :=
    le_add_of_nonneg_right (mul_nonneg (he n).le hs)
  have hp (n) {s} (hs : 0 ≤ s) : 0 < D n s := lt_of_lt_of_le zero_lt_one (hd n hs)
  have hb (n) {s} (hs : 0 ≤ s) : HasDerivAt (b n) (1 / D n s ^ 2) s := by
    have hD : HasDerivAt (D n) (e n) s := by
      simpa [D] using (((hasDerivAt_id' s).const_mul (e n)).const_add 1)
    have h := (hasDerivAt_id' s).fun_div hD (hp n hs).ne'
    rw [show 1 * D n s - s * e n = 1 by unfold D; ring] at h
    exact h
  have hren (n) : IsRenormalizer (b n) := by
    refine ⟨by simp [b], fun s hs => (hb n hs).differentiableAt, ?_, (n : ℝ) + 1, ?_⟩
    · have hc : Continuous (D n) := by unfold D; fun_prop
      exact (continuousOn_const.div (hc.pow 2).continuousOn
        (fun s hs => pow_ne_zero 2 (hp n hs).ne')).congr
          (fun s hs => (hb n hs).deriv)
    · intro s hs
      rw [(hb n hs).deriv, abs_of_pos (one_div_pos.mpr (pow_pos (hp n hs) 2)),
        div_mul_eq_mul_div, one_mul, div_le_iff₀ (pow_pos (hp n hs) 2)]
      calc
        1 + s ≤ ((n : ℝ) + 1) * D n s := by
          unfold D e
          field_simp
          nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [hd n hs]) (by positivity)
  have lim (s : ℝ) : Tendsto (fun n => D n s) atTop (𝓝 1) := by
    have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (ht.mul_const s).const_add 1
  have lval (s : ℝ) : Tendsto (fun n => b n s) atTop (𝓝 s) := by
    simpa [b, Pi.div_def] using (tendsto_const_nhds (x := s)).div (lim s) one_ne_zero
  have lder (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun n => deriv (b n) s) atTop (𝓝 1) := by
    simp_rw [(hb _ hs).deriv]
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div ((lim s).pow 2) (by norm_num)
  have bound (n) (s x : ℝ) (hs : 0 ≤ s) : ‖b n s * x‖ ≤ ‖s * x‖ := by
    rw [norm_mul, norm_mul, show b n s = s / D n s from rfl, norm_div,
      Real.norm_of_nonneg (hp n hs).le]
    exact mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) (hd n hs)) (norm_nonneg _)
  let μ := (volume : Measure (Phase N)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
  have loc {u : Phase N → ℝ}
      (hu : LocallyIntegrableOn u (Set.Ici (0 : ℝ) ×ˢ Set.univ)) :
      LocallyIntegrable u μ :=
    ((locallyIntegrableOn_iff_locallyIntegrable_restrict
      (isClosed_Ici.prod isClosed_univ)).mp hu).mono_measure
        (Measure.restrict_mono (Set.prod_mono Set.Ioi_subset_Ici_self (Set.Subset.refl _)) le_rfl)
  have lq : LocallyIntegrable (Q B f) μ := loc (la.sub lb)
  have ct : Continuous (transport ψ) := by
    exact (hψ.1.continuous_fderiv (by simp)).clm_apply
      (show Continuous (fun z : Phase N => ((1 : ℝ), z.2.2, (0 : Vec N))) by fun_prop)
  have kt : HasCompactSupport (transport ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (show IsCompact (tsupport (fderiv ℝ ψ)) from hψ.2.fderiv ℝ) ?_
    intro z hz
    apply subset_tsupport
    intro h
    apply hz
    simp [transport, h]
  have it : Integrable (fun z => f z * transport ψ z) μ :=
    (loc lf).integrable_smul_right_of_hasCompactSupport ct kt
  have iq : Integrable (fun z => Q B f z * ψ z) μ :=
    lq.integrable_smul_right_of_hasCompactSupport hψ.1.continuous hψ.2
  have c0 : Continuous (fun y => ψ (0, y)) :=
    hψ.1.continuous.comp (continuous_const.prodMk continuous_id)
  have k0 : HasCompactSupport (fun y => ψ (0, y)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((show IsCompact (tsupport ψ) from hψ.2).image continuous_snd) ?_
    exact fun y hy => ⟨(0, y), subset_tsupport ψ hy, rfl⟩
  have i0 : Integrable (fun y => g y * ψ (0, y)) :=
    lg.integrable_smul_right_of_hasCompactSupport c0 k0
  have mb (n) : Measurable (b n) := by unfold b D; fun_prop
  have md (n) : Measurable (fun z => deriv (b n) (f z)) := by
    simp_rw [(hb n (pf _)).deriv]
    unfold D
    fun_prop
  let F (n : ℕ) (z : Phase N) :=
    b n (f z) * transport ψ z + deriv (b n) (f z) * Q B f z * ψ z
  have ht : Tendsto (fun n => ∫ z, F n z ∂μ) atTop
      (𝓝 (∫ z, f z * transport ψ z + Q B f z * ψ z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ (it.norm.add iq.norm) ?_ ?_
    · intro n
      exact (((mb n).comp mf).mul ct.measurable).aestronglyMeasurable.add
        (((md n).aestronglyMeasurable.mul lq.aestronglyMeasurable).mul
          hψ.1.continuous.measurable.aestronglyMeasurable)
    · intro n
      refine Eventually.of_forall fun z => (norm_add_le _ _).trans
        (add_le_add (bound n _ _ (pf z)) ?_)
      rw [mul_assoc, norm_mul, (hb n (pf z)).deriv, norm_div, norm_one, norm_pow,
        Real.norm_of_nonneg (hp n (pf z)).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        exact div_le_self zero_le_one (by nlinarith [hd n (pf z)]))
    · refine Eventually.of_forall fun z => ?_
      simpa [F] using ((lval (f z)).mul_const (transport ψ z)).add
        (((lder (f z) (pf z)).mul_const (Q B f z)).mul_const (ψ z))
  have h0 : Tendsto (fun n => ∫ y, b n (g y) * ψ (0, y)) atTop
      (𝓝 (∫ y, g y * ψ (0, y))) := by
    exact tendsto_integral_of_dominated_convergence _
      (fun n => (((mb n).comp mg).mul c0.measurable).aestronglyMeasurable) i0.norm
      (fun n => Eventually.of_forall fun y => bound n _ _ (pg y))
      (Eventually.of_forall fun y => (lval (g y)).mul_const (ψ (0, y)))
  exact tendsto_nhds_unique (ht.add h0)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr (fun n => (hr _ (hren n) ψ hψ).symm))
