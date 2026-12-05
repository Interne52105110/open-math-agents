import OMAStatements.S_mo_280566
import Mathlib

/-!
Euler's theorem: a ^ φ(2^ν) ≡ 1 mod 2^ν for a coprime to 2^ν, and φ(2^ν) = 2^(ν-1) * (2-1).
-/

theorem OMA.solution : type_of% @OMA.S_mo_280566.main := by
  intro a ν hν h
  have := Nat.ModEq.pow_totient h
  rwa [Nat.totient_prime_pow Nat.prime_two (by omega), show 2 - 1 = 1 from rfl, mul_one] at this
