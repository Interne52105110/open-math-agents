import OMAStatements.S_mo_56144
import Mathlib

/-!
Dirichlet theorem on primes in arithmetic progressions, `Nat.forall_exists_prime_gt_and_eq_mod` in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_56144.main := by
  intro q _ a ha n
  exact Nat.forall_exists_prime_gt_and_eq_mod ha n
