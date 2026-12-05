import OMAStatements.S_mo_314102
import Mathlib

/-!
Layer cake: the Gaussian integral equals the integral over heights s > 0 of the measure of the
superlevel set {y | s < exp (-(dist x y ^ 2) / t)}, which is the ball of radius sqrt (-t log s).
The other two parts follow by rewriting with this identity.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_314102.main := by
  intro M _ _ _ μ _ t ht
  have h1 : ∀ x : M, (∫ y, Real.exp (-(dist x y ^ 2) / t) ∂μ) =
      (∫⁻ s : ℝ in Set.Ioi 0, μ (Metric.ball x (Real.sqrt (-t * Real.log s)))).toReal := by
    intro x
    have hc : Continuous fun y => Real.exp (-(dist x y ^ 2) / t) := by fun_prop
    have hnn : 0 ≤ᵐ[μ] fun y => Real.exp (-(dist x y ^ 2) / t) :=
      Filter.Eventually.of_forall fun y => (Real.exp_pos _).le
    rw [integral_eq_lintegral_of_nonneg_ae hnn hc.aestronglyMeasurable,
      lintegral_eq_lintegral_meas_lt μ hnn hc.measurable.aemeasurable]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := Set.mem_Ioi.mp hs
    show μ _ = μ _
    congr 1
    ext y
    show s < _ ↔ dist y x < _
    rw [dist_comm y x, ← Real.log_lt_iff_lt_exp hs', Real.lt_sqrt dist_nonneg, lt_div_iff₀ ht]
    constructor <;> intro h <;> linarith
  refine ⟨h1, ?_, ?_⟩
  · simp only [h1]
  · intro hb x z
    rw [h1 x, h1 z]
    simp only [hb x z]
