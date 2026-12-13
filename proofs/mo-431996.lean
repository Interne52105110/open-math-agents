import OMAStatements.S_mo_431996
import Mathlib

/-!
Work entrywise. For X = cac we have Xb ≤ cbc and b ≤ b^s.
Multiplying these comparisons through by nonnegative factors also covers zero entries.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n a b c s ha hb hc hab hs hs'
  apply Finset.sum_le_sum
  intro i _
  have hx := mul_nonneg (mul_nonneg (hc i) (ha i)) (hc i)
  have h₁ : b i ≤ b i ^ s := by
    have h := Real.rpow_le_rpow_of_exponent_ge' (hb i)
      (show b i ≤ 1 by linarith [hab i, ha i]) hs.le hs'.le
    rw [Real.rpow_one] at h
    exact h
  have h₂ : c i * a i * c i * b i ≤ c i * b i * c i := by
    calc
      _ = c i * b i * c i * a i := by ring
      _ ≤ c i * b i * c i := mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (hc i) (hb i)) (hc i)) (by linarith [hab i, hb i])
  rw [Real.rpow_add_of_nonneg hx zero_le_one hs.le, Real.rpow_one, mul_assoc,
    mul_comm ((c i * b i * c i) ^ s)]
  apply mul_le_mul_of_nonneg_left _ hx
  calc
    _ ≤ (c i * a i * c i) ^ s * b i ^ s :=
      mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hx _)
    _ = (c i * a i * c i * b i) ^ s := (Real.mul_rpow hx (hb i)).symm
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hx (hb i)) h₂ hs.le
