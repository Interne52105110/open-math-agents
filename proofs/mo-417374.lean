import OMAStatements.S_mo_417374
import Mathlib

/-!
Fermat's right triangle theorem: the equation `a ^ 4 + b ^ 4 = c ^ 2` has no solution in integers
with `a` and `b` nonzero. This is proved in Mathlib by infinite descent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_417374.main := by
  intro a b c ha hb
  exact not_fermat_42 ha hb
