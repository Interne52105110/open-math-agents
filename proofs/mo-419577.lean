import OMAStatements.S_mo_419577
import Mathlib

/-!
Take `f x = exp (1 / x)` and `ν = unitVolume.withDensity ρ` with `ρ x = exp (-(1 / x))`.
The density is positive and measurable, so `ν` and `unitVolume` have the same null sets, and
`‖f‖ * ρ = 1`, so `f` is `ν`-integrable. If `f` were in `L^p` of `unitVolume` for some `p > 0`,
then `exp (p / x) ≥ p / x` would make `x⁻¹` integrable on `(0, 1]`, which it is not.
-/

open MeasureTheory Set OMA.S_mo_419577 in
theorem OMA.solution : type_of% @OMA.S_mo_419577.main := by
  have hfin : IsFiniteMeasure unitVolume :=
    ⟨by rw [unitVolume, Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hρ : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(1 / x))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hf : Measurable fun x : ℝ => Real.exp (1 / x) := by fun_prop
  refine ⟨unitVolume.withDensity (fun x => ENNReal.ofReal (Real.exp (-(1 / x)))),
    fun x => Real.exp (1 / x), withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' hρ.aemeasurable
      (Filter.Eventually.of_forall fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'), ?_, ?_⟩
  · rw [memLp_one_iff_integrable]
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    have h1 : ∀ x : ℝ, ENNReal.ofReal (Real.exp (-(1 / x))) * ‖Real.exp (1 / x)‖ₑ = 1 := by
      intro x
      rw [Real.enorm_of_nonneg (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
    show ∫⁻ x, ‖Real.exp (1 / x)‖ₑ ∂(unitVolume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-(1 / x))))) < ⊤
    rw [lintegral_withDensity_eq_lintegral_mul _ hρ hf.enorm]
    simp only [Pi.mul_apply, h1, lintegral_one]
    exact measure_lt_top _ _
  · intro p hp hmem
    have hint := hmem.integrable_norm_rpow'
    rw [ENNReal.toReal_ofReal hp.le] at hint
    have hmemI : ∀ᵐ x ∂unitVolume, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have hinv : Integrable (fun x : ℝ => x⁻¹) unitVolume := by
      refine (hint.const_mul p⁻¹).mono' measurable_inv.aestronglyMeasurable ?_
      filter_upwards [hmemI] with x hx
      show ‖x⁻¹‖ ≤ p⁻¹ * ‖Real.exp (1 / x)‖ ^ p
      rw [Real.norm_of_nonneg (inv_nonneg.2 hx.1.le), Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_mul]
      have := Real.add_one_le_exp (1 / x * p)
      calc x⁻¹ = p⁻¹ * (1 / x * p) := by
            rw [one_div, mul_comm x⁻¹ p, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
        _ ≤ p⁻¹ * Real.exp (1 / x * p) := by gcongr; linarith
    have hII : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hinv
    rw [intervalIntegrable_inv_iff] at hII
    rcases hII with h | h
    · exact zero_ne_one h
    · exact h Set.left_mem_uIcc
