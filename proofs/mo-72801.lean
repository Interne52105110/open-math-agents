import OMAStatements.S_mo_72801
import Mathlib

/-!
Use a common nonzero denominator for both rows.
The four resulting identities are polynomial.
-/

theorem OMA.solution : type_of% @OMA.S_mo_72801.main := by
  intro a b c d hab hac
  have h := sub_ne_zero.mpr hab
  rw [show b - a = -(a - b) by ring]
  refine ⟨?_, ?_, ?_, ?_, sub_ne_zero.mpr hac⟩
  all_goals
    field_simp
    ring
