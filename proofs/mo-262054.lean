import OMAStatements.S_mo_262054
import Mathlib

/-!
Clear the powers of the nonzero parameter and expand both products.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262054.main := by
  intro a b c t ht
  field_simp
  ring
