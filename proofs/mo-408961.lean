import OMAStatements.S_mo_408961
import Mathlib

/-!
Each summand only grows when the divisor count is replaced by its maximum with the threshold:
`d(n) ≤ max d(n) t` and `rpow` with a positive exponent is monotone on nonnegative bases.
So the new sum dominates the old one, and the bound follows by transitivity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_408961.main := by
  intro x c a δ A _ _ ha _ _ _ h
  refine le_trans h (Finset.sum_le_sum fun n _ => ?_)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_left _ _) ha.le
