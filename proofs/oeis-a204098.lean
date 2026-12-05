import OMAStatements.S_oeis_a204098
import Mathlib

/-!
Put the side `n` on the x-axis and the apex at height `2/n`, horizontal position `u`, so that
`2 n u = b^2 - a^2 + n^2` and Heron gives `n^2 (b^2 - u^2) = 4`.  With `s = n (b+u)/2 > 0` one has
`s * n (b-u)/2 = 1`, and `x = (s-1)/(s+1)` lies in `(-1,1)`; then `b n (1-x^2) = 2(1+x^2)`,
`u n (1-x^2) = 4x`, and `y = n (1-x^2) a` satisfies `y^2 = quartic n x` (polynomial identities).
Conversely `a = |y| / (n(1-x^2))`, `b = 2(1+x^2)/(n(1-x^2))` give Heron product 16, and a positive
Heron product forces the triangle inequalities.  For `n = 5`: `a = 401/858`, `b = 4097/858`.
-/

open OMA.S_oeis_a204098 in
theorem OMA.solution : type_of% @OMA.S_oeis_a204098.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · unfold HasTriangle quartic
    obtain ⟨N, hN⟩ : ∃ N : ℚ, N = n := ⟨_, rfl⟩
    rw [← hN]
    have hNpos : 0 < N := by rw [hN]; exact_mod_cast hn
    have hN0 : N ≠ 0 := hNpos.ne'
    constructor
    · rintro ⟨a, b, -, hb, -, -, -, hP⟩
      obtain ⟨u, hu⟩ : ∃ u : ℚ, 2 * N * u = b ^ 2 - a ^ 2 + N ^ 2 :=
        ⟨(b ^ 2 - a ^ 2 + N ^ 2) / (2 * N), by field_simp⟩
      have hbu : N ^ 2 * (b ^ 2 - u ^ 2) = 4 := by
        linear_combination (1 / 4 : ℚ) * hP -
          (1 / 4 : ℚ) * (2 * N * u + (b ^ 2 - a ^ 2 + N ^ 2)) * hu
      have hb2 : u ^ 2 < b ^ 2 := by
        by_contra h
        have h' := not_lt.mp h
        nlinarith [sq_nonneg N]
      have hbpu : 0 < b + u := by
        by_contra h
        have h' := not_lt.mp h
        nlinarith [mul_nonneg (neg_nonneg.mpr h') (by linarith : (0 : ℚ) ≤ b - u)]
      obtain ⟨s, hs⟩ : ∃ s : ℚ, s = N * (b + u) / 2 := ⟨_, rfl⟩
      have hspos : 0 < s := by
        rw [hs]
        exact div_pos (mul_pos hNpos hbpu) two_pos
      have hss : s * (N * b - s) = 1 := by
        rw [hs]
        linear_combination hbu / 4
      have hss2 : s * (s - u * N) = 1 := by
        rw [hs]
        linear_combination hbu / 4
      have hs1pos : 0 < s + 1 := by linarith
      have hs1 : s + 1 ≠ 0 := hs1pos.ne'
      obtain ⟨x, hx⟩ : ∃ x : ℚ, x * (s + 1) = s - 1 :=
        ⟨(s - 1) / (s + 1), div_mul_cancel₀ _ hs1⟩
      have F1 : b * N * (1 - x ^ 2) = 2 * (1 + x ^ 2) := by
        have h : (s + 1) ^ 2 * (b * N * (1 - x ^ 2) - 2 * (1 + x ^ 2)) = 0 := by
          linear_combination (-(b * N + 2) * (x * (s + 1) + s - 1)) * hx + 4 * hss
        have h' := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hs1)
        linarith
      have F2 : u * N * (1 - x ^ 2) = 4 * x := by
        have h : (s + 1) ^ 2 * (u * N * (1 - x ^ 2) - 4 * x) = 0 := by
          linear_combination (-(u * N) * (x * (s + 1) + s - 1) - 4 * (s + 1)) * hx - 4 * hss2
        have h' := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hs1)
        linarith
      have F3 : a ^ 2 = b ^ 2 + N ^ 2 - 2 * N * u := by linear_combination hu
      refine ⟨x, N * (1 - x ^ 2) * a, ?_, ?_, ?_⟩
      · by_contra h
        have h' := not_lt.mp h
        have := mul_le_mul_of_nonneg_right h' hs1pos.le
        linarith
      · by_contra h
        have h' := not_lt.mp h
        have := mul_le_mul_of_nonneg_right h' hs1pos.le
        linarith
      · linear_combination (N ^ 2 * (1 - x ^ 2) ^ 2) * F3 +
          (b * N * (1 - x ^ 2) + 2 * (1 + x ^ 2)) * F1 - 2 * N ^ 2 * (1 - x ^ 2) * F2
    · rintro ⟨x, y, hx1, hx2, hy⟩
      have hD : 0 < 1 - x ^ 2 := by nlinarith
      have hQ : 0 < y ^ 2 := by
        rw [hy]
        nlinarith [sq_nonneg (N ^ 2 * (1 - x ^ 2) - 4 * x), mul_pos hD hD]
      have hY : 0 < |y| := abs_pos.mpr (by rintro rfl; norm_num at hQ)
      have hY2 : |y| ^ 2 = (N ^ 4 + 4) * x ^ 4 + 8 * N ^ 2 * x ^ 3 -
          2 * (N ^ 4 - 4) * x ^ 2 - 8 * N ^ 2 * x + (N ^ 4 + 4) := by
        rw [sq_abs]
        exact hy
      have hND : 0 < N * (1 - x ^ 2) := mul_pos hNpos hD
      obtain ⟨a, ha, hapos⟩ : ∃ a : ℚ, a * (N * (1 - x ^ 2)) = |y| ∧ 0 < a :=
        ⟨|y| / (N * (1 - x ^ 2)), div_mul_cancel₀ _ hND.ne', div_pos hY hND⟩
      obtain ⟨b, hb, hbpos⟩ : ∃ b : ℚ, b * (N * (1 - x ^ 2)) = 2 * (1 + x ^ 2) ∧ 0 < b :=
        ⟨2 * (1 + x ^ 2) / (N * (1 - x ^ 2)), div_mul_cancel₀ _ hND.ne',
          div_pos (by positivity) hND⟩
      have key : (a * (N * (1 - x ^ 2)) + b * (N * (1 - x ^ 2)) + N * (N * (1 - x ^ 2))) *
          (-(a * (N * (1 - x ^ 2))) + b * (N * (1 - x ^ 2)) + N * (N * (1 - x ^ 2))) *
          (a * (N * (1 - x ^ 2)) - b * (N * (1 - x ^ 2)) + N * (N * (1 - x ^ 2))) *
          (a * (N * (1 - x ^ 2)) + b * (N * (1 - x ^ 2)) - N * (N * (1 - x ^ 2))) =
          16 * (N * (1 - x ^ 2)) ^ 4 := by
        rw [ha, hb]
        linear_combination (-(|y| ^ 2 + ((N ^ 4 + 4) * x ^ 4 + 8 * N ^ 2 * x ^ 3 -
          2 * (N ^ 4 - 4) * x ^ 2 - 8 * N ^ 2 * x + (N ^ 4 + 4))) +
          2 * ((2 * (1 + x ^ 2)) ^ 2 + (N * (N * (1 - x ^ 2))) ^ 2)) * hY2
      have hP : (a + b + N) * (-a + b + N) * (a - b + N) * (a + b - N) = 16 := by
        have h4 : (N * (1 - x ^ 2)) ^ 4 *
            ((a + b + N) * (-a + b + N) * (a - b + N) * (a + b - N) - 16) = 0 := by
          linear_combination key
        have h' := (mul_eq_zero.mp h4).resolve_left (pow_ne_zero 4 hND.ne')
        linarith
      have hsum : 0 < a + b + N := by linarith
      have hpqr : 0 < (-a + b + N) * (a - b + N) * (a + b - N) := by
        by_contra h
        have h' := not_lt.mp h
        nlinarith [mul_nonneg hsum.le (neg_nonneg.mpr h')]
      refine ⟨a, b, hapos, hbpos, ?_, ?_, ?_, hP⟩
      · by_contra h
        have h' := not_lt.mp h
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℚ) ≤ -a + b + N)
          (by linarith : (0 : ℚ) ≤ a - b + N)) (by linarith : (0 : ℚ) ≤ N - a - b)]
      · by_contra h
        have h' := not_lt.mp h
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℚ) ≤ -a + b + N)
          (by linarith : (0 : ℚ) ≤ b - a - N)) (by linarith : (0 : ℚ) ≤ a + b - N)]
      · by_contra h
        have h' := not_lt.mp h
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℚ) ≤ a - b - N)
          (by linarith : (0 : ℚ) ≤ a - b + N)) (by linarith : (0 : ℚ) ≤ a + b - N)]
  · unfold HasTriangle
    refine ⟨401 / 858, 4097 / 858, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
