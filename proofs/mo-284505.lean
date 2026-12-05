import OMAStatements.S_mo_284505
import Mathlib

/-! The Dirac mass at `0` gives mass `1` to `[0, 1]` (which contains `0`) and mass `0` to `(0, 1)`
(which does not); the integral of a function against it is its value at `0`. -/

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (0 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := fun h => lt_irrefl _ h.1
  refine ⟨MeasureTheory.Measure.dirac_apply_of_mem h0, ?_, ?_, ?_⟩
  · rw [MeasureTheory.Measure.dirac_apply' _ measurableSet_Ioo]
    exact Set.indicator_of_notMem h1 _
  · rw [MeasureTheory.integral_dirac]
    exact Set.indicator_of_mem h0 _
  · rw [MeasureTheory.integral_dirac]
    exact Set.indicator_of_notMem h1 _
