import OMAStatements.S_mo_25052
import Mathlib

/-!
This is Carathéodory's theorem as stated in Mathlib (`convexHull_eq_union`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_25052.main := by
  intro n s
  exact convexHull_eq_union
