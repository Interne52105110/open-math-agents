import OMAStatements.S_mo_314526
import Mathlib

/-!
Tightness: Markov's inequality applied to Y n ^ 2 with threshold R ^ 2, where C ≤ ε R ^ 2.
Anti-concentration (Paley-Zygmund type): with r ^ 2 = v / 4, A = {r ≤ |Y n|} and t > 0,
pointwise Y ^ 2 ≤ r ^ 2 + (t / 2) Y ^ 4 + 1_A / (2 t); integrating gives
v ≤ v / 4 + (t / 2) D + μ(A) / (2 t), and t = v / (2 D + 1) yields μ(A) ≥ v t.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_314526.main := by
  intro Ω _ μ _ X v C D hX hv hC hD mean Y h
  refine ⟨fun ε hε => ⟨Real.sqrt (C / ε) + 1, by positivity, fun n => ?_⟩, Real.sqrt v / 2,
    v ^ 2 / (2 * D + 1), div_pos (Real.sqrt_pos.2 hv) two_pos,
    div_pos (pow_pos hv 2) (by linarith), fun n => ?_⟩
  · obtain ⟨hi2, -, -, hC2, -⟩ := h n
    have hR : C / ε < (Real.sqrt (C / ε) + 1) ^ 2 := by
      have := Real.sq_sqrt (div_nonneg hC hε.le)
      nlinarith [Real.sqrt_nonneg (C / ε)]
    have hCe : ε * (C / ε) = C := mul_div_cancel₀ C hε.ne'
    have hCR : C ≤ ε * (Real.sqrt (C / ε) + 1) ^ 2 := by
      linarith [mul_lt_mul_of_pos_left hR hε]
    have hm := mul_meas_ge_le_integral_of_nonneg (f := fun ω => Y n ω ^ 2)
      (ae_of_all μ fun ω => sq_nonneg (Y n ω)) hi2 ((Real.sqrt (C / ε) + 1) ^ 2)
    have hsub : {ω | Real.sqrt (C / ε) + 1 ≤ |Y n ω|} ⊆
        {ω | (Real.sqrt (C / ε) + 1) ^ 2 ≤ Y n ω ^ 2} := by
      intro ω hω
      have h0 : 0 ≤ Real.sqrt (C / ε) + 1 := by positivity
      have h1 := pow_le_pow_left₀ h0 hω 2
      rw [sq_abs] at h1
      exact h1
    have hmono := measureReal_mono (μ := μ) hsub
    have hR2 : 0 < (Real.sqrt (C / ε) + 1) ^ 2 := by positivity
    have h3 : (Real.sqrt (C / ε) + 1) ^ 2 * μ.real {ω | Real.sqrt (C / ε) + 1 ≤ |Y n ω|} ≤
        (Real.sqrt (C / ε) + 1) ^ 2 * ε := by
      nlinarith [mul_le_mul_of_nonneg_left hmono hR2.le]
    nlinarith
  · obtain ⟨hi2, hi4, hv2, -, hD4⟩ := h n
    have hD1 : 0 < 2 * D + 1 := by linarith
    obtain ⟨t, htd⟩ : ∃ t : ℝ, t = v / (2 * D + 1) := ⟨_, rfl⟩
    have ht : 0 < t := by rw [htd]; exact div_pos hv hD1
    have htt : t * (2 * D + 1) = v := by rw [htd]; exact div_mul_cancel₀ v hD1.ne'
    have hr2 : (Real.sqrt v / 2) ^ 2 = v / 4 := by
      rw [div_pow, Real.sq_sqrt hv.le]
      norm_num
    have hmeas : Measurable (Y n) :=
      Measurable.div_const (Finset.measurable_sum _ fun i _ => (hX _).sub_const _) _
    set A := {ω | Real.sqrt v / 2 ≤ |Y n ω|} with hAdef
    have hA : MeasurableSet A := measurableSet_le measurable_const hmeas.abs
    have h2t : 0 < 2 * t := mul_pos two_pos ht
    have hw : 1 / (2 * t) * (2 * t) = 1 := one_div_mul_cancel h2t.ne'
    have hw0 : 0 < 1 / (2 * t) := one_div_pos.2 h2t
    have alg : ∀ z : ℝ, z ^ 2 ≤ t / 2 * z ^ 4 + 1 / (2 * t) := by
      intro z
      have e : t / 2 * z ^ 4 + 1 / (2 * t) - z ^ 2 = 1 / (2 * t) * (t * z ^ 2 - 1) ^ 2 := by
        linear_combination (z ^ 2 - t * z ^ 4 / 2) * hw
      nlinarith [mul_nonneg hw0.le (sq_nonneg (t * z ^ 2 - 1))]
    have hpt : ∀ ω, Y n ω ^ 2 ≤ v / 4 + t / 2 * Y n ω ^ 4 + 1 / (2 * t) * A.indicator 1 ω := by
      intro ω
      have h4 : 0 ≤ t / 2 * Y n ω ^ 4 := mul_nonneg (by linarith) (by positivity)
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        have := alg (Y n ω)
        linarith
      · rw [Set.indicator_of_notMem hω]
        have hlt : |Y n ω| < Real.sqrt v / 2 := lt_of_not_ge hω
        have h5 := pow_lt_pow_left₀ hlt (abs_nonneg (Y n ω)) two_ne_zero
        rw [sq_abs, hr2] at h5
        linarith
    have I1 : Integrable (fun ω => v / 4 + t / 2 * Y n ω ^ 4) μ :=
      (integrable_const _).add (hi4.const_mul _)
    have I2 : Integrable (fun ω => 1 / (2 * t) * A.indicator 1 ω) μ :=
      ((integrable_const (1 : ℝ)).indicator hA).const_mul _
    have hint : ∫ ω, Y n ω ^ 2 ∂μ ≤
        ∫ ω, (v / 4 + t / 2 * Y n ω ^ 4 + 1 / (2 * t) * A.indicator 1 ω) ∂μ :=
      integral_mono hi2 (I1.add I2) hpt
    rw [integral_add I1 I2, integral_add (integrable_const _) (hi4.const_mul _), integral_const,
      integral_const_mul, integral_const_mul, integral_indicator_one hA, probReal_univ,
      smul_eq_mul, one_mul] at hint
    have e1 : t / 2 * ∫ ω, Y n ω ^ 4 ∂μ ≤ t / 2 * D := mul_le_mul_of_nonneg_left hD4 (by linarith)
    have e2 : t / 2 * D ≤ v / 4 := by linarith
    have e3 : v / 2 ≤ 1 / (2 * t) * μ.real A := by linarith
    have e4 := mul_le_mul_of_nonneg_left e3 h2t.le
    have e5 : 2 * t * (1 / (2 * t) * μ.real A) = μ.real A := by
      linear_combination μ.real A * hw
    have hδ : v ^ 2 / (2 * D + 1) = v * t := by
      rw [htd]
      ring
    rw [hδ]
    linarith
