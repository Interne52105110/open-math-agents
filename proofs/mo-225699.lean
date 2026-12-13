import OMAStatements.S_mo_225699
import Mathlib

/-!
The prime is odd, so doubling the halved exponent recovers p minus three.
Factor the two powers of two using this common exponent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_225699.main := by
  intro p hp h
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := ho
  have he : (p - 3) / 2 * 2 = p - 3 := by omega
  have hpow : (2 : ℤ) ^ p = 2 ^ (p - 3) * 2 ^ 3 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 3 ≤ p)]
  refine ⟨by norm_num, by omega, ?_⟩
  rw [mul_pow, ← pow_mul, he, hpow, one_pow]
  ring
