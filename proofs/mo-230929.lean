import OMAStatements.S_mo_230929
import Mathlib

/-!
Expand the derivatives with the product rule; both sides become the same polynomial.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_230929.main := by
  intro R _ f
  simp only [derivative_mul, derivative_add, derivative_X]
  ring
