import OMAStatements.S_mo_239166
import Mathlib

/-!
Expanding both finite sums, only the pairs (1,6), (2,3), (3,2), (6,1) contribute, giving
a 1 + a 2 + a 3 + a 6, which is the sum over the divisors {1, 2, 3, 6} of 6.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239166.main := by
  intro a
  have h6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [h6]
  simp [Finset.sum_range_succ]
  ring
