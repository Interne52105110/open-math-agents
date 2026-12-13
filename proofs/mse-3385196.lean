import OMAStatements.S_mse_3385196
import Mathlib

/-!
Clearing denominators would give an integer strictly between
two consecutive integers, namely twice S minus one and twice S.
-/

open OMA.S_mse_3385196 in
theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k h
  have hs : (0 : ℚ) < S := by exact_mod_cast hS
  norm_num [similarity] at h
  field_simp at h
  have he : 4 * (S : ℚ) ^ 2 = k * (1 + 2 * (S : ℚ)) := by
    nlinarith
  have he' : 4 * S ^ 2 = k * (1 + 2 * S) := by exact_mod_cast he
  rcases le_or_gt (2 * S) k with hk | hk
  · nlinarith [Nat.mul_le_mul_right (1 + 2 * S) hk]
  · nlinarith [Nat.mul_le_mul_right (1 + 2 * S) (show k + 1 ≤ 2 * S by omega)]
