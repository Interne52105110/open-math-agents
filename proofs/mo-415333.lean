import OMAStatements.S_mo_415333
import Mathlib

/-!
Double angle formulas: sin (2 x) = 2 sin x cos x with x = 2^(n+1), and
cos (2 y) = 2 cos y ^ 2 - 1 = 1 - 2 sin y ^ 2 with y = 2^n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_415333.main := by
  intro n
  have h1 : (2 : ℝ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have h2 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
  rw [h1, Real.sin_two_mul, h2, Real.cos_two_mul]
  linear_combination (4 * Real.sin (2 * 2 ^ n)) * Real.sin_sq_add_cos_sq ((2 : ℝ) ^ n)
