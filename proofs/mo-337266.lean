import OMAStatements.S_mo_337266
import Mathlib

/-!
Both positive summands vanish on every measurable set missing the point.
Taking complements handles the remaining sets.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_337266.main := by
  intro X _ _ x μ ν _ _ t ht ht' h
  have hz (s : Set X) (hs : MeasurableSet s) (hx : x ∉ s) : μ s = 0 ∧ ν s = 0 := by
    have e := (dirac_eq_zero_iff_not_mem (a := x) hs).mpr hx
    rw [h, Measure.add_apply, Measure.smul_apply, Measure.smul_apply] at e
    change t * μ s + (1 - t) * ν s = 0 at e
    rw [add_eq_zero, mul_eq_zero, mul_eq_zero] at e
    exact ⟨e.1.resolve_left ht.ne', e.2.resolve_left (tsub_pos_of_lt ht').ne'⟩
  constructor
  · ext s hs
    by_cases hx : x ∈ s
    · rw [Measure.dirac_apply_of_mem hx, ← prob_compl_eq_zero_iff hs]
      exact (hz _ hs.compl (by simpa using hx)).1
    · exact (hz s hs hx).1.trans ((dirac_eq_zero_iff_not_mem hs).mpr hx).symm
  · ext s hs
    by_cases hx : x ∈ s
    · rw [Measure.dirac_apply_of_mem hx, ← prob_compl_eq_zero_iff hs]
      exact (hz _ hs.compl (by simpa using hx)).2
    · exact (hz s hs hx).2.trans ((dirac_eq_zero_iff_not_mem hs).mpr hx).symm
