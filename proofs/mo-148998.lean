import OMAStatements.S_mo_148998
import Mathlib

/-!
An algebra equivalence commutes with the structure map.
-/

theorem OMA.solution : type_of% @OMA.S_mo_148998.main := by
  intro F K _ _ _ σ a
  exact σ.commutes a
