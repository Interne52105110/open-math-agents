import OMAStatements.S_mo_420930
import Mathlib

/-!
Cancel the inverse equivalences and use the algebra laws in the source.
-/

theorem OMA.solution : type_of% @OMA.S_mo_420930.main := by
  intro k A B _ _ _ _ _ W
  simp [mul_assoc, mul_add, add_mul]
