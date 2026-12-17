import OMAStatements.S_mo_220069
import Mathlib

/-!
The abelianization carries a commutative group structure.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220069.main := by
  intro G _ x y
  exact mul_comm x y
