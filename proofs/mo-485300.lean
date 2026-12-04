import OMAStatements.S_mo_485300
import Mathlib

/-! These are the monad laws of the Giry monad as proved in Mathlib. -/

theorem OMA.solution : type_of% @OMA.S_mo_485300.main := by
  intro X Y Z _ _ _
  exact ⟨MeasureTheory.Measure.measurable_dirac, MeasureTheory.Measure.measurable_join,
    fun _ _ hs => MeasureTheory.Measure.join_apply hs,
    fun _ hf => MeasureTheory.Measure.measurable_bind' hf,
    fun _ hf x => MeasureTheory.Measure.dirac_bind hf x,
    fun _ => MeasureTheory.Measure.bind_dirac,
    fun _ _ _ hf hg => MeasureTheory.Measure.bind_bind hf.aemeasurable hg.aemeasurable⟩
