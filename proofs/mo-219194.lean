import OMAStatements.S_mo_219194
import Mathlib

/-!
All quantities are finite computations on the explicit 5 x 10 matrix,
so the whole conjunction is checked by kernel evaluation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219194.main := by
  decide +kernel
