import OMAStatements.S_mo_157952
import Mathlib

/-!
Use normalization and the uniqueness criterion for sigma-finite invariant measures.
-/

open MeasureTheory MeasureTheory.Measure in
theorem OMA.solution : type_of% @OMA.S_mo_157952.main := by
  intro G _ _ _ _ _ _ K
  refine ⟨inferInstance, haarMeasure_self, ?_⟩
  intro μ _ _
  exact (haarMeasure_eq_iff K μ).symm
