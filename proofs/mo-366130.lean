import OMAStatements.S_mo_366130
import Mathlib

/-!
The statement is false in dimension `n = 3`. There the latitude weight is `1`, so the sphere
transform is `sin r / r`. Take for `K` a smooth even bump equal to `1` on `[-100, 100]` and
vanishing outside `(-150, 150)`. For `k = m + 1` and `N = 2 ^ m`, the dyadic kernel equals
`sin r / r` on `(150 N, 200 N]`, so the weighted `L¹` norm is at least
`150 N ∫_{150N}^{200N} sin² r dr ≥ 150 N (25 N - 1)`, which grows like `4 ^ k`, not `2 ^ k`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366130.main) := by
  intro hmain
  obtain ⟨K, hK1, hK0, hKe⟩ : ∃ K : SchwartzMap ℝ ℂ, (∀ x : ℝ, |x| ≤ 100 → K x = 1) ∧
      (∀ x : ℝ, 150 ≤ |x| → K x = 0) ∧ ∀ x, K (-x) = K x := by
    let B : ContDiffBump (0 : ℝ) := ⟨100, 150, by norm_num, by norm_num⟩
    have hc : HasCompactSupport (⇑Complex.ofRealCLM ∘ ⇑B) :=
      B.hasCompactSupport.comp_left (map_zero _)
    refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp B.contDiff), ?_, ?_, ?_⟩
    · intro x hx
      show Complex.ofRealCLM (B x) = 1
      rw [B.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx)]
      simp
    · intro x hx
      show Complex.ofRealCLM (B x) = 0
      rw [B.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx)]
      simp
    · intro x
      show Complex.ofRealCLM (B (-x)) = Complex.ofRealCLM (B x)
      rw [B.neg]
  obtain ⟨C, hC0, hC⟩ :=hmain 3 (by norm_num) K hKe (fun r hr => hK1 r hr.le)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, (2 : ℝ) ^ m = N := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [← hN]; positivity
  have hN1 : 1 ≤ N := by rw [← hN]; exact one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (m + 1) = 2 * N := by rw [pow_succ, hN]; ring
  rw [hN] at hm
  have hk := hC (m + 1) (by omega)
  rw [h2] at hk
  -- the sphere transform in dimension 3
  have hST : ∀ r : ℝ, r ≠ 0 → OMA.S_mo_366130.sphereTransform 3 r = Real.sin r / r := by
    intro r hr
    have hw : ∀ t, OMA.S_mo_366130.latitudeWeight 3 t = 1 := by
      intro t
      unfold OMA.S_mo_366130.latitudeWeight
      norm_num
    have hnum : ∫ t in (-1 : ℝ)..1, Real.cos (r * t) = 2 * Real.sin r / r := by
      rw [intervalIntegral.integral_comp_mul_left Real.cos hr, integral_cos, mul_neg, mul_one,
        Real.sin_neg, smul_eq_mul]
      ring
    have hden : ∫ _ in (-1 : ℝ)..1, (1 : ℝ) = 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    unfold OMA.S_mo_366130.sphereTransform
    rw [if_neg (show (3 : ℕ) ≠ 1 by norm_num)]
    simp only [hw, mul_one]
    rw [hnum, hden]
    ring
  -- the dyadic kernel on (150 N, 200 N]
  have hker : ∀ r ∈ Set.Ioc (150 * N) (200 * N),
      OMA.S_mo_366130.dyadicKernel 3 K (m + 1) r =
        ((OMA.S_mo_366130.sphereTransform 3 r : ℝ) : ℂ) := by
    intro r hr
    have hr0 : 0 < r := lt_trans (by linarith) hr.1
    unfold OMA.S_mo_366130.dyadicKernel
    rw [Nat.add_sub_cancel, h2, hN]
    have hA : |r / (2 * N)| ≤ 100 := by
      rw [abs_of_pos (div_pos hr0 (by linarith)), div_le_iff₀ (by linarith)]
      linarith [hr.2]
    have hB : 150 ≤ |r / N| := by
      rw [abs_of_pos (div_pos hr0 hNpos), le_div_iff₀ hNpos]
      linarith [hr.1]
    rw [hK1 _ hA, hK0 _ hB, sub_zero, one_mul]
  have hpt : ∀ r ∈ Set.Ioc (150 * N) (200 * N),
      ENNReal.ofReal (150 * N * Real.sin r ^ 2) ≤
        ENNReal.ofReal (r ^ (3 - 1) * ‖OMA.S_mo_366130.dyadicKernel 3 K (m + 1) r‖) := by
    intro r hr
    have hr0 : 0 < r := lt_trans (by linarith) hr.1
    rw [hker r hr, hST r hr0.ne', Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hr0]
    apply ENNReal.ofReal_le_ofReal
    have e : r ^ (3 - 1) * (|Real.sin r| / r) = r * |Real.sin r| := by
      rw [show (3 : ℕ) - 1 = 2 from rfl, div_eq_mul_inv]
      linear_combination (r * |Real.sin r|) * mul_inv_cancel₀ hr0.ne'
    rw [e]
    have h1 : Real.sin r ^ 2 ≤ |Real.sin r| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin r), Real.abs_sin_le_one r]
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 150 * N)
    have h4 := mul_le_mul_of_nonneg_right hr.1.le (abs_nonneg (Real.sin r))
    linarith
  have hint : 150 * N * (25 * N - 1) ≤ ∫ r in (150 * N)..(200 * N), 150 * N * Real.sin r ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [Real.sin_sq_add_cos_sq (150 * N), Real.sin_sq_add_cos_sq (200 * N),
      sq_nonneg (Real.sin (150 * N) + Real.cos (150 * N)),
      sq_nonneg (Real.sin (200 * N) - Real.cos (200 * N))]
  have hlow : ENNReal.ofReal (150 * N * (25 * N - 1)) ≤ OMA.S_mo_366130.kernelL1 3 K (m + 1) := by
    calc ENNReal.ofReal (150 * N * (25 * N - 1))
        ≤ ENNReal.ofReal (∫ r in (150 * N)..(200 * N), 150 * N * Real.sin r ^ 2) :=
          ENNReal.ofReal_le_ofReal hint
      _ = ∫⁻ r in Set.Ioc (150 * N) (200 * N), ENNReal.ofReal (150 * N * Real.sin r ^ 2) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            (Continuous.integrableOn_Ioc (by fun_prop))
            (MeasureTheory.ae_of_all _ fun r => mul_nonneg (by linarith) (sq_nonneg _))
      _ ≤ ∫⁻ r in Set.Ioc (150 * N) (200 * N),
            ENNReal.ofReal (r ^ (3 - 1) * ‖OMA.S_mo_366130.dyadicKernel 3 K (m + 1) r‖) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ioc hpt
      _ ≤ OMA.S_mo_366130.kernelL1 3 K (m + 1) := by
          unfold OMA.S_mo_366130.kernelL1
          exact MeasureTheory.lintegral_mono_set
            (fun r hr => lt_trans (by linarith : (0 : ℝ) < 150 * N) hr.1)
  have hfin := hlow.trans hk
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (by linarith))] at hfin
  have h5 := mul_lt_mul_of_pos_right hm hNpos
  have h6 := mul_le_mul_of_nonneg_left hN1 hNpos.le
  nlinarith
