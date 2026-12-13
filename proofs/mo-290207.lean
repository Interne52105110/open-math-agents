import OMAStatements.S_mo_290207
import Mathlib

/-!
Polynomial constraints are closed. Integrate the lengths of vertical
sections, which are empty outside the base and intervals on the base.
-/

open OMA.S_mo_290207 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_290207.main := by
  intro d m n f g
  have hc : IsClosed (semialgebraicSet f g) := by
    unfold semialgebraicSet
    rw [Set.ofPred_and]
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_eq (f j).continuous_eval continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le (g j).continuous_eval continuous_const
  refine ⟨hc, fun hb => Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc, hb⟩, ?_⟩
  intro φ hφ
  have hs := hc.measurableSet
  rw [Measure.prod_apply, ← lintegral_indicator hs]
  · apply lintegral_congr
    intro x
    by_cases hx : x ∈ semialgebraicSet f g
    · rw [Set.indicator_of_mem hx]
      have he : Prod.mk x ⁻¹' {p : (Fin d → ℝ) × ℝ |
          p.1 ∈ semialgebraicSet f g ∧ 0 ≤ p.2 ∧ p.2 ≤ φ p.1} = Set.Icc 0 (φ x) := by
        ext t
        simp [hx]
      rw [he, Real.volume_Icc, sub_zero]
    · simp [Set.preimage, hx]
  · exact (measurable_fst hs).inter ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hφ.comp measurable_fst)))
