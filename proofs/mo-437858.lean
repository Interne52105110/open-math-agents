import OMAStatements.S_mo_437858
import Mathlib

/-!
Transport summability and the sum along the given equivalence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_437858.main := by
  intro a p ha
  exact ⟨p.summable_iff.mpr ha, p.tsum_eq a⟩
