import OMAStatements.S_mo_202001
import Mathlib

/-!
Let `ν = vol.withDensity h`, a measure of total mass `∫⁻ h ≤ 1`. Then `∫⁻ h * ‖f‖ₑ ∂vol` is the
`L¹(ν)` norm of `f`, which is at most its `Lᵖ(ν)` norm since `ν` has mass at most one. Finally
`∫⁻ ‖f‖ₑ ^ p ∂ν = ∫⁻ h * ‖f‖ₑ ^ p ∂vol ≤ K * ∫⁻ ‖f‖ₑ ^ p ∂vol` because `h ≤ K`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_202001.main := by
  intro M _ vol h f K p hh hf hp hK h1
  have hp0 : 0 < p := by linarith
  have hpinv : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
  have hfν : AEStronglyMeasurable f (vol.withDensity h) :=
    hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hνuniv : vol.withDensity h Set.univ ≤ 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact h1
  have e1 : ∫⁻ y, h y * ‖f y‖ₑ ∂vol = eLpNorm' f 1 (vol.withDensity h) := by
    rw [eLpNorm'_eq_lintegral_enorm]
    simp only [ENNReal.rpow_one, div_one]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hh.aemeasurable hf.enorm]
    rfl
  have e2 := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ one_pos hp hfν
  have e3 : vol.withDensity h Set.univ ^ (1 / 1 - 1 / p) ≤ 1 := by
    refine ENNReal.rpow_le_one hνuniv ?_
    rw [div_one, sub_nonneg, div_le_one hp0]
    exact hp
  have e4 : eLpNorm' f p (vol.withDensity h) ≤ K ^ (1 / p) * eLpNorm' f p vol := by
    rw [eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm,
      ← ENNReal.mul_rpow_of_nonneg _ _ hpinv]
    apply ENNReal.rpow_le_rpow _ hpinv
    rw [lintegral_withDensity_eq_lintegral_mul₀ hh.aemeasurable (hf.enorm.pow_const p),
      ← lintegral_const_mul'' K (hf.enorm.pow_const p)]
    exact lintegral_mono fun y => mul_le_mul_of_nonneg_right (hK y) zero_le
  calc ∫⁻ y, h y * ‖f y‖ₑ ∂vol = eLpNorm' f 1 (vol.withDensity h) := e1
    _ ≤ eLpNorm' f p (vol.withDensity h) * vol.withDensity h Set.univ ^ (1 / 1 - 1 / p) := e2
    _ ≤ eLpNorm' f p (vol.withDensity h) * 1 := mul_le_mul_of_nonneg_left e3 zero_le
    _ = eLpNorm' f p (vol.withDensity h) := mul_one _
    _ ≤ K ^ (1 / p) * eLpNorm' f p vol := e4
