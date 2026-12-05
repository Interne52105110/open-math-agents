import OMAStatements.S_mo_288505
import Mathlib

/-!
The double sum factors as (sum of x^m) times (sum of y^n). Since min m n < q - 1,
one of the exponents is below q - 1, and the power sum over a finite field with
such an exponent vanishes (FiniteField.sum_pow_lt_card_sub_one).
-/

theorem OMA.solution : type_of% @OMA.S_mo_288505.main := by
  intro K _ _ m n h
  have e : ∑ x : K, ∑ y : K, x ^ m * y ^ n = (∑ x : K, x ^ m) * (∑ y : K, y ^ n) := by
    rw [Finset.sum_mul_sum]
  rw [e]
  rcases min_lt_iff.1 h with h1 | h1
  · rw [FiniteField.sum_pow_lt_card_sub_one K m h1, zero_mul]
  · rw [FiniteField.sum_pow_lt_card_sub_one K n h1, mul_zero]
