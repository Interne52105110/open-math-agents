import OMAStatements.S_mo_509165
import Mathlib

/-!
Ferrari's method. The cubic forces 17/2 < r < 9. With s = sqrt (1 + 8 r) and w = 58 / s,
s^2 satisfies u^3 - 75 u^2 + 403 u - 841 = 0, and the quartic factors (times 4096) as
2 ((8x - 5 - s)^2 - D) ((8x - 5 + s)^2 + E) with D, E > 0; the second factor never vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_509165.main := by
  intro r hr
  have hr1 : 17 / 2 < r := by
    by_contra h
    rw [not_lt] at h
    by_cases hc : 0 ≤ r ^ 2 - r / 2 - 1 / 4
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) hc]
    · rw [not_le] at hc
      have h1 : -1 / 2 < r := by nlinarith
      have h2 : r < 1 := by nlinarith
      nlinarith [mul_pos (by linarith : (0:ℝ) < 9 - (17 / 2 - r))
        (by linarith : (0:ℝ) < 1 / 4 + r / 2 - r ^ 2), sq_nonneg (r - 1 / 4)]
  have hr2 : r < 9 := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by positivity : (0:ℝ) ≤ r ^ 2 + 4)]
  set s := Real.sqrt (1 + 8 * r) with hs
  have hs2 : s ^ 2 = 1 + 8 * r := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs9 : s < 9 := by nlinarith
  set w := 58 / s with hw_def
  have hw : w * s = 58 := by rw [hw_def]; exact div_mul_cancel₀ 58 hs0.ne'
  have hw0 : 0 < w := div_pos (by norm_num) hs0
  have hw6 : 6 < w := by nlinarith
  have hu : (s ^ 2) ^ 3 - 75 * (s ^ 2) ^ 2 + 403 * s ^ 2 - 841 = 0 := by
    rw [hs2]; linear_combination 512 * hr
  have hw2 : w ^ 2 * s ^ 2 = 3364 := by linear_combination (w * s + 58) * hw
  have hK : (4 * s ^ 4 - 300 * s ^ 2 + 1612 - w ^ 2) * s ^ 2 = 0 := by
    linear_combination 4 * hu - hw2
  have hK0 : 4 * s ^ 4 - 300 * s ^ 2 + 1612 - w ^ 2 = 0 :=
    (mul_eq_zero.mp hK).resolve_right (pow_ne_zero 2 hs0.ne')
  have h8r : 8 * r = s ^ 2 - 1 := by linarith
  have hkey : ∀ x : ℝ, 4096 * (2 * x ^ 4 - 5 * x ^ 3 + 3 * x + 1) =
      2 * ((8 * x - 5 - s) ^ 2 - (74 - 8 * r + w)) * ((8 * x - 5 + s) ^ 2 + (8 * r - 74 + w)) := by
    intro x
    rw [h8r]
    linear_combination (8 * (8 * x - 5)) * hw - 2 * hK0
  have hD : 0 < 74 - 8 * r + w := by linarith
  have hE : 0 < 8 * r - 74 + w := by linarith
  set q := Real.sqrt (74 - 8 * r + w) with hq
  have hq2 : q ^ 2 = 74 - 8 * r + w := Real.sq_sqrt hD.le
  have hq0 : 0 < q := Real.sqrt_pos.mpr hD
  refine ⟨fun h => by linarith, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 := hkey x
    rw [hx, mul_zero] at h1
    have hE' : 0 < (8 * x - 5 + s) ^ 2 + (8 * r - 74 + w) := by
      linarith [sq_nonneg (8 * x - 5 + s)]
    have h3 : ((8 * x - 5 - s) ^ 2 - (74 - 8 * r + w)) * ((8 * x - 5 + s) ^ 2 + (8 * r - 74 + w))
        = 0 := by linarith
    have h2 := (mul_eq_zero.mp h3).resolve_right hE'.ne'
    have h4 : (8 * x - 5 - s - q) * (8 * x - 5 - s + q) = 0 := by linear_combination h2 - hq2
    rcases mul_eq_zero.mp h4 with h | h
    · right; linarith
    · left; linarith
  · have h5 : (8 * x - 5 - s) ^ 2 - (74 - 8 * r + w) = 0 := by
      rcases hx with h | h <;> rw [h] <;> linear_combination hq2
    linear_combination (1 / 4096) * hkey x +
      ((8 * x - 5 + s) ^ 2 + (8 * r - 74 + w)) / 2048 * h5
