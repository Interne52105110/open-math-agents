import OMAStatements.S_mo_407674
import Mathlib

/-!
On the frontier the distance to `x` is at least the infimum distance, so the integrand is bounded
by the constant `1 / infDist ^ (n - 1)`. Monotonicity of the integral against this integrable
constant, whose integral is the measure of the frontier times the constant, gives the bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_407674.main := by
  intro n Ω σ _ x hδ
  have hpow : 0 < Metric.infDist x (frontier Ω) ^ (n - 1) := pow_pos hδ _
  have hle : ∀ z ∈ frontier Ω, (1 : ℝ) / dist x z ^ (n - 1) ≤
      1 / Metric.infDist x (frontier Ω) ^ (n - 1) := by
    intro z hz
    exact one_div_le_one_div_of_le hpow
      (pow_le_pow_left₀ hδ.le (Metric.infDist_le_dist_of_mem hz) _)
  have h1 : ∫ z in frontier Ω, (1 : ℝ) / dist x z ^ (n - 1) ∂σ ≤
      ∫ _z in frontier Ω, (1 : ℝ) / Metric.infDist x (frontier Ω) ^ (n - 1) ∂σ := by
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun z => ?_) (MeasureTheory.integrable_const _) ?_
    · show (0 : ℝ) ≤ 1 / dist x z ^ (n - 1)
      positivity
    · exact MeasureTheory.ae_restrict_of_forall_mem isClosed_frontier.measurableSet hle
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one_div] at h1
  exact h1
