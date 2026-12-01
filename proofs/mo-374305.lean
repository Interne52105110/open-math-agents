import OMAStatements.S_mo_374305
import Mathlib

/-!
Eight explicit values: `k!² + 1` is `2, 5, 37, 577, 14401` (primes) for `k ≤ 5`, and has the factors `13`, `101`, `17` for `k = 6, 7, 8`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_374305.main := by
  intro k h1 h8
  interval_cases k <;> norm_num [Nat.factorial]
