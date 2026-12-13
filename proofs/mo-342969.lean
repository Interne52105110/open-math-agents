import OMAStatements.S_mo_342969
import Mathlib

/-!
Evaluate the sum on measurable sets using the Dirac formula.
On the whole space the indicators are all one.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_342969.main := by
  intro X _ w θ hw P
  constructor
  · constructor
    simpa [P, Measure.sum_apply] using hw
  · intro A hA
    simp [P, Measure.sum_apply _ hA, Measure.dirac_apply' _ hA]
