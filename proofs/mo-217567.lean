import OMAStatements.S_mo_217567
import Mathlib

/-!
Reflection exchanges the summands in the numerator and the factors
in the denominator. On the open interval both factors are positive,
so the remaining identity reduces to polynomial arithmetic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x hx hx'
  have hy : 0 < 1 - x := sub_pos.mpr hx'
  unfold OMA.S_mo_217567.g
  constructor
  · rw [sub_sub_cancel]
    ring
  · dsimp only
    field_simp
    ring
