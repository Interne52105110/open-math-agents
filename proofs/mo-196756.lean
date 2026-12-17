import OMAStatements.S_mo_196756
import Mathlib

/-!
Apply the strong law to bounded complex waves at countably many frequencies.
Continuity extends equality to all frequencies and identifies the densities.
-/

open OMA.S_mo_196756 Filter MeasureTheory ProbabilityTheory in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_196756.main := by
  intro E _ _ _ _ _ _ m _ p hp _ t ht Ω _ P _ X hd hi
  have hw : Measurable wave := by unfold wave; fun_prop
  have law : ∀ᵐ ω ∂P, ∀ i, Tendsto (observed (fun j => X i j ω)) atTop
      (𝓝 (charFun (m.withDensity p) (t i))) := by
    rw [ae_all_iff]
    intro i
    let Y := fun j => wave ∘ X i j
    have d := fun j => (hd i j).comp hw
    have hint : Integrable (Y 0) P := by
      apply Integrable.mono' (integrable_const (1 : ℝ)) (d 0).aemeasurable_fst.aestronglyMeasurable
      exact Eventually.of_forall fun ω => by simp [wave]
    have eq : charFun (m.withDensity p) (t i) = ∫ ω, Y 0 ω ∂P := by
      rw [charFun_apply, (d 0).integral_eq]
      simp only [Function.comp_apply, wave, InnerProductSpace.toDualMap_apply_apply,
        real_inner_comm (t i)]
    rw [eq]
    exact strong_law_ae Y hint (fun j k h => (hi i j k h).comp hw hw)
      (fun j => (d j).trans (d 0).symm)
  filter_upwards [law] with ω h
  intro q hq _
  rw [← withDensity_eq_iff_of_sigmaFinite hp hq]
  constructor
  · intro he
    apply Measure.ext_of_charFun
    apply ht.equalizer continuous_charFun continuous_charFun
    exact funext fun i => tendsto_nhds_unique (h i) (he i)
  · intro e
    rw [← e]
    exact h
