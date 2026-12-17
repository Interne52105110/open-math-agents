import OMAStatements.S_mo_427887
import Mathlib

/-!
At a coordinate outside both supports, both summands vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_427887.main := by
  intro d v w i hi
  change v i + w i ≠ 0 at hi
  change v i ≠ 0 ∨ w i ≠ 0
  by_contra h
  push Not at h
  exact hi (by rw [h.1, h.2, add_zero])
