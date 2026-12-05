import OMAStatements.S_oeis_a180638
import Mathlib

/-!
Write `t` for the cube root of `Z`, so `t ^ 3 = Z` and `t` is nonnegative. The floor of
`1.22 * Z + 3.1 * t` is `m` exactly when `(m - 1.22 * Z) / 3.1 ≤ t < (m + 1 - 1.22 * Z) / 3.1`, and
since cubing is increasing on nonnegative reals this follows from the two rational inequalities
`((m - 1.22 * Z) / 3.1) ^ 3 ≤ Z < ((m + 1 - 1.22 * Z) / 3.1) ^ 3`, checked for each `Z`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a180638.main := by
  have H : ∀ (Z : ℕ) (m : ℤ), 0 ≤ ((m : ℝ) - 1.22 * Z) / 3.1 →
      (((m : ℝ) - 1.22 * Z) / 3.1) ^ 3 ≤ Z →
      (Z : ℝ) < (((m : ℝ) + 1 - 1.22 * Z) / 3.1) ^ 3 →
      OMA.S_oeis_a180638.bound Z = m := by
    intro Z m h0 h1 h2
    have ht0 : (0 : ℝ) ≤ (Z : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg Z) _
    have ht3 : ((Z : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = Z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg Z)]
      norm_num
    have hd0 : 0 ≤ ((m : ℝ) + 1 - 1.22 * Z) / 3.1 := by
      have e : ((m : ℝ) + 1 - 1.22 * Z) / 3.1 = ((m : ℝ) - 1.22 * Z) / 3.1 + 1 / 3.1 := by ring
      rw [e]
      exact add_nonneg h0 (by norm_num)
    have hc : ((m : ℝ) - 1.22 * Z) / 3.1 ≤ (Z : ℝ) ^ (1 / 3 : ℝ) :=
      (pow_le_pow_iff_left₀ h0 ht0 (by norm_num)).mp (h1.trans (le_of_eq ht3.symm))
    have hd : (Z : ℝ) ^ (1 / 3 : ℝ) < ((m : ℝ) + 1 - 1.22 * Z) / 3.1 :=
      (pow_lt_pow_iff_left₀ ht0 hd0 (by norm_num)).mp (lt_of_eq_of_lt ht3 h2)
    have hc2 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 3.1)).mp hc
    have hd2 := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3.1)).mp hd
    unfold OMA.S_oeis_a180638.bound
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  refine ⟨H 1 4 ?_ ?_ ?_,
    H 2 6 ?_ ?_ ?_,
    H 3 8 ?_ ?_ ?_,
    H 4 9 ?_ ?_ ?_,
    H 5 11 ?_ ?_ ?_,
    H 6 12 ?_ ?_ ?_,
    H 7 14 ?_ ?_ ?_,
    H 8 15 ?_ ?_ ?_,
    H 9 17 ?_ ?_ ?_,
    H 10 18 ?_ ?_ ?_,
    H 11 20 ?_ ?_ ?_,
    H 12 21 ?_ ?_ ?_,
    H 13 23 ?_ ?_ ?_,
    H 14 24 ?_ ?_ ?_,
    H 15 25 ?_ ?_ ?_,
    H 16 27 ?_ ?_ ?_,
    H 17 28 ?_ ?_ ?_,
    H 18 30 ?_ ?_ ?_,
    H 19 31 ?_ ?_ ?_,
    H 20 32 ?_ ?_ ?_,
    H 21 34 ?_ ?_ ?_,
    H 22 35 ?_ ?_ ?_,
    H 23 36 ?_ ?_ ?_,
    H 24 38 ?_ ?_ ?_,
    H 25 39 ?_ ?_ ?_,
    H 26 40 ?_ ?_ ?_,
    H 27 42 ?_ ?_ ?_,
    H 28 43 ?_ ?_ ?_,
    H 29 44 ?_ ?_ ?_,
    H 30 46 ?_ ?_ ?_,
    H 31 47 ?_ ?_ ?_,
    H 32 48 ?_ ?_ ?_,
    H 33 50 ?_ ?_ ?_,
    H 34 51 ?_ ?_ ?_,
    H 35 52 ?_ ?_ ?_,
    H 36 54 ?_ ?_ ?_,
    H 37 55 ?_ ?_ ?_,
    H 38 56 ?_ ?_ ?_,
    H 39 58 ?_ ?_ ?_,
    H 40 59 ?_ ?_ ?_,
    H 41 60 ?_ ?_ ?_,
    H 42 62 ?_ ?_ ?_,
    H 43 63 ?_ ?_ ?_,
    H 44 64 ?_ ?_ ?_,
    H 45 65 ?_ ?_ ?_,
    H 46 67 ?_ ?_ ?_,
    H 47 68 ?_ ?_ ?_,
    H 48 69 ?_ ?_ ?_,
    H 49 71 ?_ ?_ ?_,
    H 50 72 ?_ ?_ ?_,
    H 51 73 ?_ ?_ ?_,
    H 52 75 ?_ ?_ ?_,
    H 53 76 ?_ ?_ ?_,
    H 54 77 ?_ ?_ ?_,
    H 55 78 ?_ ?_ ?_,
    H 56 80 ?_ ?_ ?_,
    H 57 81 ?_ ?_ ?_,
    H 58 82 ?_ ?_ ?_,
    H 59 84 ?_ ?_ ?_,
    H 60 85 ?_ ?_ ?_,
    H 61 86 ?_ ?_ ?_,
    H 62 87 ?_ ?_ ?_,
    H 63 89 ?_ ?_ ?_,
    H 64 90 ?_ ?_ ?_,
    H 65 91 ?_ ?_ ?_,
    H 66 93 ?_ ?_ ?_,
    H 67 94 ?_ ?_ ?_,
    H 68 95 ?_ ?_ ?_,
    H 69 96 ?_ ?_ ?_,
    H 70 98 ?_ ?_ ?_,
    H 71 99 ?_ ?_ ?_,
    H 72 100 ?_ ?_ ?_,
    H 73 102 ?_ ?_ ?_⟩ <;> norm_num
