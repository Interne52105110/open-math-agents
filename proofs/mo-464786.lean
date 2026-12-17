import OMAStatements.S_mo_464786
import Mathlib

/-!
Apply closedness of metric spheres to the metric induced by the norm.
-/

theorem OMA.solution : type_of% @OMA.S_mo_464786.main := by
  intro E _ c r
  exact Metric.isClosed_sphere
