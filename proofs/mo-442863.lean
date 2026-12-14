import OMAStatements.S_mo_442863
import Mathlib

/-!
Fix one compactly supported approximant within one of the limit.
Its norm plus two dominates the entire tail for either finite measure.
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_442863.main := by
  intro n μ ν₁ ν₂ h₁ h₂ h F f hd hc hu
  have near := Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one
  obtain ⟨N,hN⟩ := near.exists
  have conv (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν] :
      Tendsto (fun k => ∫ x, F k x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F N x‖ + 2)
      (Eventually.of_forall fun k => (hd k).continuous.aestronglyMeasurable) ?_
      (((hd N).continuous.integrable_of_hasCompactSupport (hc N)).norm.add
        (integrable_const _)) (Eventually.of_forall fun x => hu.tendsto_at x)
    filter_upwards [near] with k hk
    refine Eventually.of_forall fun x => ?_
    have a := hN x
    have b := hk x
    rw [Real.dist_eq, abs_lt] at a b
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [le_abs_self (F N x), neg_le_abs (F N x)]
  exact ((conv ν₁).sub (conv ν₂)).congr' (Eventually.of_forall fun k =>
    (h (F k) (hd k) (hc k)).symm)
