import OMAStatements.S_mo_144261
import Mathlib

/-!
Take the measure with density |ψ|^2 with respect to μ. Its total mass is the square of the
L2 norm of ψ, which is 1, so it is a probability measure, and its value on a measurable set is
the integral of the density by definition. Uniqueness: two measures agreeing on all measurable
sets are equal.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_144261.main := by
  intro X _ μ ψ hψ
  have hpt : ∀ x, ENNReal.ofReal (‖ψ x‖ ^ 2) = ‖ψ x‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  have hJ : ∫⁻ x, ‖ψ x‖ₑ ^ (2 : ℝ) ∂μ = 1 := by
    have h1 : eLpNorm ψ 2 μ = 1 := by
      rw [← ENNReal.toReal_eq_one_iff, ← Lp.norm_def]
      exact hψ
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h1
    simp only [ENNReal.toReal_ofNat] at h1
    calc ∫⁻ x, ‖ψ x‖ₑ ^ (2 : ℝ) ∂μ
        = ((∫⁻ x, ‖ψ x‖ₑ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) :=
          (ENNReal.rpow_inv_rpow two_ne_zero _).symm
      _ = 1 := by rw [← one_div, h1, ENNReal.one_rpow]
  refine ⟨μ.withDensity (fun x => ENNReal.ofReal (‖ψ x‖ ^ 2)), ⟨⟨?_⟩, fun s hs => ?_⟩, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp only [hpt]
    exact hJ
  · exact withDensity_apply _ hs
  · rintro ν ⟨_, hν⟩
    exact Measure.ext fun s hs => by rw [hν s hs, withDensity_apply _ hs]
