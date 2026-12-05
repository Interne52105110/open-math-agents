import OMAStatements.S_mo_369262
import Mathlib

/-!
The function 2x^2 is minimal at 0 and has derivative 4x, so x - f'(x) = -3x and the iterates
are (-3)^n. Given C > 0, pick n with C^2 < 3^n; since n + 1 <= 3^n (Bernoulli), squaring gives
C^2 (n+1) < 3^n * 3^n, hence C sqrt(n+1) < 3^n = |(-3)^n|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  intro f x
  have hd : ∀ y : ℝ, deriv f y = 4 * y := fun y => by
    have h := (hasDerivAt_pow 2 y).const_mul (2 : ℝ)
    rw [h.deriv]
    norm_num
    ring
  refine ⟨fun y => by simp only [f]; nlinarith [sq_nonneg y], pow_zero _, fun n => ?_,
    fun C hC => ?_⟩
  · show (-3 : ℝ) ^ (n + 1) = (-3) ^ n - deriv f ((-3) ^ n)
    rw [hd]
    ring
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C ^ 2) (by norm_num : (1 : ℝ) < 3)
    refine ⟨n, ?_⟩
    have hab : |x n| = 3 ^ n := by
      show |(-3 : ℝ) ^ n| = 3 ^ n
      rw [abs_pow]
      norm_num
    rw [hab]
    have hn1 : (n : ℝ) + 1 ≤ 3 ^ n := by
      have h := one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) n
      norm_num at h
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hT : (0 : ℝ) < 3 ^ n := by positivity
    have hs0 : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
    have hs2 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : C ^ 2 * ((n : ℝ) + 1) < 3 ^ n * ((n : ℝ) + 1) := mul_lt_mul_of_pos_right hn hpos
    have h2 : (3 : ℝ) ^ n * ((n : ℝ) + 1) ≤ 3 ^ n * 3 ^ n := mul_le_mul_of_nonneg_left hn1 hT.le
    have h3 : 0 ≤ C * Real.sqrt ((n : ℝ) + 1) + 3 ^ n := by positivity
    nlinarith
