import OMAStatements.S_mo_397315
import Mathlib

/-!
Apply the decomposition identity to the given pair of measures.
-/

theorem OMA.solution : type_of% @OMA.S_mo_397315.main := by
  intro α _ mu nu _
  exact MeasureTheory.Measure.singularPart_add_rnDeriv mu nu
