import OMAStatements.S_mo_134290
import Mathlib

/-!
The cubic is a positive quadratic plus a multiple of the product
of the three interpolation factors. Bound the adverse term on [1,2].
The derivative identity follows from the quadratic equation for a.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134290.main := by
  intro a ha p hp
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 89 by norm_num)
  have hn := Real.sqrt_nonneg 89
  have hlo : -(1/4 : ℝ) ≤ a := by nlinarith
  have hhi : a ≤ 0 := by nlinarith
  have he : a ^ 2 - 9 / 2 * a - 1 / 2 = 0 := by rw [ha]; nlinarith
  have h1 : p 1 = 1 := by rw [hp]; ring
  have h2 : p 2 = 1 := by rw [hp]; ring
  have hd (x : ℝ) : deriv p x =
      a * (3 * x ^ 2) + (1 / 2 - 6 * a) * (2 * x) + (11 * a - 3 / 2) := by
    rw [funext hp]
    convert ((((((hasDerivAt_pow 3 x).const_mul a).add
      ((hasDerivAt_pow 2 x).const_mul (1 / 2 - 6 * a))).add
      ((hasDerivAt_id' x).const_mul (11 * a - 3 / 2))).add_const 2).sub_const
        (6 * a)).deriv using 1
    all_goals norm_num
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [h1, h2, hp, hp]
    ring
  · rw [h1, h2, hd, hd, hd, hd]
    linear_combination -he
  intro x hx
  have hq : p x = 7 / 8 + (x - 3 / 2) ^ 2 / 2 +
      (-a) * ((x - 1) * (x - 2)) * (3 - x) := by rw [hp]; ring
  rw [hq]
  by_cases h : 1 ≤ x
  · have hb : -(1/4 : ℝ) ≤ (x - 1) * (x - 2) := by nlinarith [sq_nonneg (x - 3 / 2)]
    have hc := mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr hhi)
    have hd' : -(1/16 : ℝ) ≤ (-a) * ((x - 1) * (x - 2)) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr hx), sq_nonneg (x - 3 / 2)]
  · have hb : 0 ≤ (x - 1) * (x - 2) := mul_nonneg_of_nonpos_of_nonpos
      (by linarith) (by linarith)
    have hc := mul_nonneg (mul_nonneg (neg_nonneg.mpr hhi) hb) (sub_nonneg.mpr hx)
    nlinarith [sq_nonneg (x - 3 / 2)]
