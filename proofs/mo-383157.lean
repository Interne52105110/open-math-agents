import OMAStatements.S_mo_383157
import Mathlib

/-!
Outside zero sum all terms vanish. On zero sum substitute the last index and expand.
-/

theorem OMA.solution : type_of% @OMA.S_mo_383157.main := by
  constructor
  · intro n m
    unfold OMA.S_mo_383157.virasoroCocycle
    by_cases h : n + m = 0
    · rw [if_pos h, if_pos (by omega), show m = -n by omega]
      push_cast
      ring
    · rw [if_neg h, if_neg (by omega), neg_zero]
  · intro n m k
    unfold OMA.S_mo_383157.virasoroCocycle
    by_cases h : n + m + k = 0
    · rw [if_pos h, if_pos (by omega), if_pos (by omega), show k = -(n + m) by omega]
      push_cast
      ring
    · rw [if_neg h, if_neg (by omega), if_neg (by omega)]
      ring
