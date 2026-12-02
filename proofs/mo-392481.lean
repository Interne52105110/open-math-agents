import OMAStatements.S_mo_392481
import Mathlib

/-!
Write p = 2 k + 1. The value x = k gives 2 x + 1 = p and max 1 |x| = k = (p - 1) / 2. Conversely
a nonzero multiple of p has absolute value at least p, so |2 x + 1| is at least p and |x| is at
least (p - 1) / 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392481.main := by
  intro p hp hp2
  have h3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := by omega
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by omega
  constructor
  · show ∃ x : ℤ, 2 * x + 1 ≠ 0 ∧ (p : ℤ) ∣ 2 * x + 1 ∧ ((p : ℤ) - 1) / 2 = max 1 |x|
    refine ⟨(k : ℤ), by omega, ⟨1, by omega⟩, ?_⟩
    rw [abs_of_nonneg hk0, max_eq_right hk1]
    omega
  · rintro m ⟨x, hx0, ⟨q, hq⟩, rfl⟩
    have hp0 : (0 : ℤ) ≤ (p : ℤ) := by omega
    have h1 : ((p : ℤ) - 1) / 2 ≤ |x| := by
      rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
      · have hq1 : q ≤ -1 := by omega
        have h2 : (p : ℤ) * q ≤ (p : ℤ) * (-1) := mul_le_mul_of_nonneg_left hq1 hp0
        have h4 := neg_abs_le x
        omega
      · rw [hq0, mul_zero] at hq
        exact absurd hq hx0
      · have hq1 : 1 ≤ q := by omega
        have h2 : (p : ℤ) * 1 ≤ (p : ℤ) * q := mul_le_mul_of_nonneg_left hq1 hp0
        have h4 := le_abs_self x
        omega
    exact h1.trans (le_max_right _ _)
