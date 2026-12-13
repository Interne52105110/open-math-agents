import OMAStatements.S_mo_44918
import Mathlib

/-!
Transitivity of the algebra norm in a finite free tower follows
from the determinant formula for restriction of scalars.
-/

theorem OMA.solution : type_of% @OMA.S_mo_44918.main := by
  intro C B A _ _ _ _ _ _ _ _ _ _ _ a
  exact (Algebra.norm_norm (R := C) (S := B) (a := a)).symm
