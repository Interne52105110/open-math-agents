import OMAStatements.S_mo_145067
import Mathlib

/-!
The statement is false. Take d = 1, E the closed unit ball, u0 its indicator and p = 2.
For t = s^2 with s small and 1 < |x| < 1 + s, the ball of radius s around the point
c = ((|x| - 1 + s)/|x|) x lies in x - E and in the ball of radius 3 s, where the heat
kernel is at least (sqrt(4 pi) s)⁻¹ exp(-9/4); so u(t, x) is at least a constant k > 0.
Hence the L^2 norm of u(t) on the complement of E is at least k sqrt(s C / 2), which is
larger than t = s^2 for small s, and the quotient does not tend to 0.
-/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145067.main) := by
  intro h
  obtain ⟨B, hB⟩ : ∃ B : Set (EuclideanSpace ℝ (Fin 1)), B = Metric.closedBall 0 1 := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u : EuclideanSpace ℝ (Fin 1) → ℝ, u = B.indicator (fun _ => (1 : ℝ)) :=
    ⟨_, rfl⟩
  have hBm : MeasurableSet B := by rw [hB]; exact measurableSet_closedBall
  have hBfin : volume B < ⊤ := by rw [hB]; exact measure_closedBall_lt_top
  have hBpos : 0 < volume B := by rw [hB]; exact Metric.measure_closedBall_pos volume 0 one_pos
  have hu0nn : ∀ y, 0 ≤ u₀ y := by
    intro y
    rw [hu₀]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) y
  have hmem : ∀ q : ENNReal, MemLp u₀ q volume := by
    intro q
    rw [hu₀]
    exact memLp_indicator_const q hBm 1 (Or.inr hBfin.ne)
  have hsupp : OMA.S_mo_145067.essentialSupport u₀ = B := by
    have hset : {x | u₀ x ≠ 0} = B := by
      ext x
      by_cases hx : x ∈ B <;> simp [hu₀, hx]
    unfold OMA.S_mo_145067.essentialSupport
    rw [hset]
    apply Set.Subset.antisymm
    · refine Measure.support_restrict_subset.trans ?_
      rw [hB, Metric.isClosed_closedBall.closure_eq]
      exact Set.inter_subset_left
    · have h1 : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ (volume.restrict B).support := by
        have := Measure.interior_inter_support
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1)))) (s := B)
        rw [Measure.support_eq_univ, Set.inter_univ, hB, interior_closedBall _ one_ne_zero] at this
        rw [hB]
        exact this
      have h2 := closure_minimal h1 Measure.isClosed_support
      rw [closure_ball _ one_ne_zero] at h2
      rw [hB] at h2 ⊢
      exact h2
  have key := h 1 one_pos B (by rw [hB]; exact Metric.isClosed_closedBall) hBpos hBfin u₀
    (Filter.Eventually.of_forall hu0nn) 2 (by norm_num) (hmem 1) (hmem _) hsupp
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)).toReal :=
    ⟨_, rfl⟩
  have hCpos : 0 < C := by
    rw [hC]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hball : ∀ (c : EuclideanSpace ℝ (Fin 1)) (r : ℝ), 0 ≤ r →
      volume (Metric.ball c r) = ENNReal.ofReal (r * C) := by
    intro c r hr
    rw [Measure.addHaar_ball volume c hr, finrank_euclideanSpace_fin, pow_one,
      ENNReal.ofReal_mul hr, hC, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  obtain ⟨κ, hκdef⟩ : ∃ k : ℝ, k = (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(9 / 4)) * C :=
    ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκdef]
    exact mul_pos (by positivity) hCpos
  -- pointwise lower bound
  have hlow : ∀ s : ℝ, 0 < s → s < 1 → ∀ t : Set.Ioi (0 : ℝ), (t : ℝ) = s ^ 2 →
      ∀ x : EuclideanSpace ℝ (Fin 1), 1 < ‖x‖ → ‖x‖ < 1 + s →
        κ ≤ OMA.S_mo_145067.heatEvolution u₀ t x := by
    intro s hs hs1 t htv x hx1 hx2
    have hxpos : 0 < ‖x‖ := by linarith
    obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℝ (Fin 1), c = ((‖x‖ - 1 + s) / ‖x‖) • x := ⟨_, rfl⟩
    have hcn : ‖c‖ = ‖x‖ - 1 + s := by
      rw [hc, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hxpos),
        div_mul_cancel₀ _ hxpos.ne']
    have hxc : ‖x - c‖ = 1 - s := by
      have : x - c = (1 - (‖x‖ - 1 + s) / ‖x‖) • x := by rw [hc, sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ?_, sub_mul, one_mul,
        div_mul_cancel₀ _ hxpos.ne']
      · ring
      · rw [sub_pos, div_lt_one hxpos]
        linarith
    have hK : ∀ y : EuclideanSpace ℝ (Fin 1), OMA.S_mo_145067.heatKernel t y =
        (Real.sqrt (4 * Real.pi) * s)⁻¹ * Real.exp (-(‖y‖ ^ 2) / (4 * s ^ 2)) := by
      intro y
      have h1 : Real.rpow (4 * Real.pi * s ^ 2) (((1 : ℕ) : ℝ) / 2) =
          Real.sqrt (4 * Real.pi) * s := by
        rw [Real.rpow_eq_pow, Nat.cast_one, ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
      show (Real.rpow (4 * Real.pi * (t : ℝ)) (((1 : ℕ) : ℝ) / 2))⁻¹ *
        Real.exp (-(‖y‖ ^ 2) / (4 * (t : ℝ))) = _
      rw [htv, h1]
    have hKnn : ∀ y : EuclideanSpace ℝ (Fin 1), 0 ≤ OMA.S_mo_145067.heatKernel t y := by
      intro y
      rw [hK]
      positivity
    have hKle : ∀ y : EuclideanSpace ℝ (Fin 1), OMA.S_mo_145067.heatKernel t y ≤ (Real.sqrt (4 * Real.pi) * s)⁻¹ := by
      intro y
      rw [hK]
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
      have : 0 ≤ ‖y‖ ^ 2 / (4 * s ^ 2) := by positivity
      rw [neg_div]
      linarith
    have hKc : Continuous (OMA.S_mo_145067.heatKernel (d := 1) t) := by
      have : OMA.S_mo_145067.heatKernel (d := 1) t = fun y : EuclideanSpace ℝ (Fin 1) =>
          (Real.sqrt (4 * Real.pi) * s)⁻¹ * Real.exp (-(‖y‖ ^ 2) / (4 * s ^ 2)) := funext hK
      rw [this]
      fun_prop
    have hg : Integrable (fun y => u₀ (x - y)) volume :=
      (memLp_one_iff_integrable.mp (hmem 1)).comp_sub_left x
    have hint : Integrable (fun y => OMA.S_mo_145067.heatKernel t y * u₀ (x - y)) volume :=
      hg.bdd_mul (c := (Real.sqrt (4 * Real.pi) * s)⁻¹) hKc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hKnn y)]
          exact hKle y)
    have hIon : IntegrableOn (fun _ => (Real.sqrt (4 * Real.pi) * s)⁻¹ * Real.exp (-(9 / 4)))
        (Metric.ball c s) volume := integrableOn_const measure_ball_lt_top.ne
    have hpt : ∀ y : EuclideanSpace ℝ (Fin 1), (Metric.ball c s).indicator
        (fun _ => (Real.sqrt (4 * Real.pi) * s)⁻¹ * Real.exp (-(9 / 4))) y ≤
          OMA.S_mo_145067.heatKernel t y * u₀ (x - y) := by
      intro y
      by_cases hy : y ∈ Metric.ball c s
      · rw [Set.indicator_of_mem hy]
        have hy' : ‖y - c‖ < s := by rwa [Metric.mem_ball, dist_eq_norm] at hy
        have hxy : ‖x - y‖ ≤ ‖x - c‖ + ‖c - y‖ := norm_sub_le_norm_sub_add_norm_sub x c y
        rw [norm_sub_rev c y] at hxy
        have hu1 : u₀ (x - y) = 1 := by
          rw [hu₀, Set.indicator_of_mem]
          rw [hB, mem_closedBall_zero_iff]
          linarith
        rw [hu1, mul_one, hK]
        have hyn : ‖y‖ - ‖c‖ ≤ ‖y - c‖ := norm_sub_norm_le y c
        have hy3 : ‖y‖ < 3 * s := by linarith
        gcongr
        rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg y]
      · rw [Set.indicator_of_notMem hy]
        exact mul_nonneg (hKnn y) (hu0nn _)
    simp only [OMA.S_mo_145067.heatEvolution, convolution_def, ContinuousLinearMap.mul_apply']
    calc κ = ∫ y, (Metric.ball c s).indicator
          (fun _ => (Real.sqrt (4 * Real.pi) * s)⁻¹ * Real.exp (-(9 / 4))) y := by
          rw [integral_indicator_const _ measurableSet_ball, measureReal_def, hball c s hs.le,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hκdef, mul_inv]
          linear_combination (-((Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(9 / 4)) * C)) *
            (mul_inv_cancel₀ hs.ne')
      _ ≤ _ := integral_mono (hIon.integrable_indicator measurableSet_ball) hint hpt
  -- extract a small time
  obtain ⟨T, hT, hTsub⟩ := Filter.mem_comap.mp (key (Iio_mem_nhds zero_lt_one))
  obtain ⟨ε, hε, hεsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hT
  have hε' : 0 < ε := hε
  obtain ⟨s, hs0, hs1, hs2, hs3, hs4⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧ s ≤ ε / 2 ∧
      s ≤ κ * C / 2 ∧ s ≤ 2 / C :=
    ⟨min (min (1 / 2) (ε / 2)) (min (κ * C / 2) (2 / C)),
      lt_min (lt_min (by norm_num) (by linarith))
        (lt_min (div_pos (mul_pos hκ hCpos) two_pos) (div_pos two_pos hCpos)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hs2pos : 0 < s ^ 2 := pow_pos hs0 2
  have hsε : s ^ 2 < ε := by nlinarith
  have hlt : eLpNorm (OMA.S_mo_145067.heatEvolution u₀ ⟨s ^ 2, hs2pos⟩) (ENNReal.ofReal 2)
      (volume.restrict Bᶜ) / ENNReal.ofReal (s ^ 2) < 1 := hTsub (hεsub ⟨hs2pos, hsε⟩)
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hs2pos).ne')
    (Or.inl ENNReal.ofReal_ne_top), one_mul] at hlt
  obtain ⟨x0, hx0⟩ : ∃ x0 : EuclideanSpace ℝ (Fin 1),
      x0 = (1 + s / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := ⟨_, rfl⟩
  have hx0n : ‖x0‖ = 1 + s / 2 := by
    have he : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
    rw [hx0, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hA : ∀ x ∈ Metric.ball x0 (s / 2), 1 < ‖x‖ ∧ ‖x‖ < 1 + s := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h1 := norm_sub_norm_le x x0
    have h2 := norm_sub_norm_le x0 x
    rw [norm_sub_rev x0 x] at h2
    constructor <;> linarith
  have hAc : Metric.ball x0 (s / 2) ⊆ Bᶜ := by
    intro x hx
    rw [hB, Set.mem_compl_iff, mem_closedBall_zero_iff, not_le]
    exact (hA x hx).1
  have hreal : s ^ 2 ≤ κ * Real.sqrt (s / 2 * C) := by
    have hy : s / 2 * C ≤ Real.sqrt (s / 2 * C) := by
      rw [Real.le_sqrt_self_iff]
      rw [le_div_iff₀ hCpos] at hs4
      linarith
    calc s ^ 2 ≤ κ * (s / 2 * C) := by nlinarith
      _ ≤ κ * Real.sqrt (s / 2 * C) := mul_le_mul_of_nonneg_left hy hκ.le
  have chain : ENNReal.ofReal (s ^ 2) ≤ eLpNorm (OMA.S_mo_145067.heatEvolution u₀
      ⟨s ^ 2, hs2pos⟩) (ENNReal.ofReal 2) (volume.restrict Bᶜ) := by
    calc ENNReal.ofReal (s ^ 2) ≤ ENNReal.ofReal κ * ENNReal.ofReal (Real.sqrt (s / 2 * C)) := by
          rw [← ENNReal.ofReal_mul hκ.le]
          exact ENNReal.ofReal_le_ofReal hreal
      _ = eLpNorm (fun _ => κ) (ENNReal.ofReal 2) (volume.restrict (Metric.ball x0 (s / 2))) := by
          rw [eLpNorm_const _ (by simp) (by
            rw [Ne, Measure.restrict_eq_zero, hball x0 (s / 2) (by linarith)]
            exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'),
            Measure.restrict_apply_univ, hball x0 (s / 2) (by linarith),
            ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.enorm_eq_ofReal hκ.le]
      _ ≤ eLpNorm (OMA.S_mo_145067.heatEvolution u₀ ⟨s ^ 2, hs2pos⟩) (ENNReal.ofReal 2)
            (volume.restrict (Metric.ball x0 (s / 2))) := by
          apply eLpNorm_mono_ae
          refine (ae_restrict_iff' measurableSet_ball).mpr (Filter.Eventually.of_forall ?_)
          intro x hx
          have hl := hlow s hs0 (by linarith) ⟨s ^ 2, hs2pos⟩ rfl x (hA x hx).1 (hA x hx).2
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hκ.le,
            abs_of_nonneg (hκ.le.trans hl)]
          exact hl
      _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono hAc le_rfl)
  exact absurd hlt (not_lt.mpr chain)
