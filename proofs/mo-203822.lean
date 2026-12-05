import OMAStatements.S_mo_203822
import Mathlib

/-!
The exponent (1:ℕ)-1 is zero, so the integrand is x and the integral is 1/2.
Then σ^2 = 1/2 iff (σ - √2/2)(σ + √2/2) = 0, using (√2)^2 = 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203822.main := by
  intro E B R σ _ _
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Nat.sub_self, pow_zero, one_mul, integral_id]
  constructor
  · intro h
    have hm : (σ - Real.sqrt 2 / 2) * (σ + Real.sqrt 2 / 2) = 0 := by
      linear_combination h - h2 / 4
    rcases mul_eq_zero.1 hm with h' | h'
    · left
      linarith
    · right
      linarith
  · rintro (h | h) <;> rw [h] <;> linear_combination h2 / 4
