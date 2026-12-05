import OMAStatements.S_mo_202012
import Mathlib

/-!
Write a = log 2 > 0 and b = log 3 > 0. Multiplying the hypothesis 2 < (b / a) (1 + K / a)
by a ^ 2 gives 2 a ^ 2 < b (a + K), and dividing by b gives 2 a ^ 2 / b - a < K.
-/

theorem OMA.solution : type_of% @OMA.S_mo_202012.main := by
  intro K h
  have ha := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hb := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have h1 : Real.log 2 * (Real.log 2)⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have e : Real.log 3 / Real.log 2 * (1 + K / Real.log 2) * Real.log 2 ^ 2 =
      Real.log 3 * (Real.log 2 + K) := by
    linear_combination (Real.log 3 * Real.log 2 +
      Real.log 3 * K * (Real.log 2 * (Real.log 2)⁻¹ + 1)) * h1
  have h2 := mul_lt_mul_of_pos_right h (pow_pos ha 2)
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hb]
  linarith
