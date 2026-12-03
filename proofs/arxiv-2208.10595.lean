import OMAStatements.S_arxiv_2208_10595
import Mathlib

/-!
Suppose `c ≤ a b + 1`. If `b = 1` then `a = 1` and `c ^ 2 - 3 c + 2 = 0`, impossible for `c ≥ 3`.
If `b ≥ 2`, the Markov equation gives
`(c - b) (c + b - 3 a b) = -(2 b ^ 2 + a ^ 2 - 3 a b ^ 2) ≥ 0` while `c + b - 3 a b < 0`,
so `c = b`. Then `a ^ 2 + 2 b ^ 2 = 3 a b ^ 2` forces `a = 1` and `b ^ 2 = 1`, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_10595.main := by
  have key : ∀ A B C : ℤ, 1 ≤ A → A ≤ B → B ≤ C → 3 ≤ C → C ≤ A * B + 1 →
      A ^ 2 + B ^ 2 + C ^ 2 = 3 * A * B * C → False := by
    intro A B C hA hAB hBC hC hcon h
    have hB0 : 0 ≤ B := by linarith
    have p1 : 1 * B ≤ A * B := mul_le_mul_of_nonneg_right hA hB0
    have hBcase : B = 1 ∨ 2 ≤ B := by omega
    rcases hBcase with hB1 | hB2
    · have hA1 : A = 1 := by omega
      rw [hA1, hB1] at h
      nlinarith [mul_pos (show (0 : ℤ) < C - 1 by linarith) (show (0 : ℤ) < C - 2 by linarith)]
    · have hneg : C + B - 3 * A * B < 0 := by linarith
      have f1 : 0 ≤ (A - 1) * B ^ 2 := mul_nonneg (by linarith) (sq_nonneg B)
      have f2 : A ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by linarith) hAB 2
      have hB4 : 4 ≤ B ^ 2 := by
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ B - 2 by linarith) (show (0 : ℤ) ≤ B - 2 by linarith)]
      have hprod : (C - B) * (C + B - 3 * A * B) = -(2 * B ^ 2 + A ^ 2 - 3 * A * B ^ 2) := by
        linear_combination h
      have hg : 2 * B ^ 2 + A ^ 2 - 3 * A * B ^ 2 ≤ 0 := by linarith
      have hCB : C = B := by
        by_contra hne
        have hlt : 0 < C - B := by omega
        have hm := mul_neg_of_pos_of_neg hlt hneg
        linarith
      rw [hCB] at h
      have hA1 : A = 1 := by
        by_contra hne
        have hA2 : 2 ≤ A := by omega
        have f3 : 2 * B ^ 2 ≤ A * B ^ 2 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg B)
        linarith
      rw [hA1] at h
      linarith
  intro a b c ha hab hbc h hc
  by_contra hcon
  have hcon' : c ≤ a * b + 1 := not_lt.mp hcon
  exact key a b c (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast hcon')
    (by exact_mod_cast h)
