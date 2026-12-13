import OMAStatements.S_mo_453509
import Mathlib

/-!
Apply the quotient dimension formula twice and identify the quotient by the kernel with the range.
-/

theorem OMA.solution : type_of% @OMA.S_mo_453509.main := by
  intro k V W _ _ _ _ _ _ _ f
  have h := f.ker.finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq] at h
  have h' := f.range.finrank_quotient_add_finrank
  omega
