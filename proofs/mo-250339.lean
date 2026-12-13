import OMAStatements.S_mo_250339
import Mathlib

/-!
The next term is the current term times a factor tending to zero.
Eventually this factor is at most one half.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  have ha' : 0 < a := by linarith
  have hb' : 0 < 1 / b := by positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb'.le
    (by rw [div_lt_iff₀ (by linarith : 0 < b), one_mul]; exact hb)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  apply summable_of_ratio_norm_eventually_le (show (1 / 2 : ℝ) < 1 by norm_num)
  have hl := ht.const_mul a
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi
  change a * (1 / b) ^ (2 ^ i) < 1 / 2 at hi
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    _ = (a * (1 / b) ^ (2 ^ i)) * (a ^ i * (1 / b) ^ (2 ^ i)) := by
      rw [pow_succ a, pow_succ (2 : ℕ), mul_two, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi.le (by positivity)
