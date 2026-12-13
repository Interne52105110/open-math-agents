import OMAStatements.S_mo_410531
import Mathlib

/-!
Multiplicativity makes every divisor contribute the same character value.
Exchange the two sums and apply character orthogonality at the given unit.
-/

open OMA.S_mo_410531 in
theorem OMA.solution : type_of% @OMA.S_mo_410531.main := by
  have hd (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
      twistedDivisor χ n = χ n * ((Nat.divisors n).card : ℂ) := by
    unfold twistedDivisor
    calc
      _ = ∑ _d ∈ Nat.divisors n, χ n := by
        apply Finset.sum_congr rfl
        intro d h
        rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h)]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨hd, ?_⟩
  intro q _ a ha N h
  have hn : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q.totient)
  rw [Finset.sum_filter]
  conv_rhs =>
    arg 2
    simp only [Finset.mul_sum, hd, ← mul_assoc]
    rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.sum_mul, ← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  by_cases e : (n : ZMod q) = a
  · rw [if_pos e, if_pos e.symm, Nat.cast_mul, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  · rw [if_neg e, if_neg (Ne.symm e), zero_mul, zero_mul, mul_zero]
