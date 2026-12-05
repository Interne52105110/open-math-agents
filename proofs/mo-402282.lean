import OMAStatements.S_mo_402282
import Mathlib

/-!
Write n = 4k. If x^k and y^k are both nonzero, then (x^k)^4 + (y^k)^4 = 1^4 contradicts
Fermat's Last Theorem for exponent 4 over ℚ. So one of x, y is 0 and the other satisfies
t^n = 1, whence |t| = 1. The converse uses that n is even and positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  obtain ⟨k, rfl⟩ := h4
  have hk : 0 < k := by omega
  have F := fermatLastTheoremFor_iff_rat.1 fermatLastTheoremFour
  have hev : Even (4 * k) := ⟨2 * k, by ring⟩
  have key : ∀ t : ℚ, t ^ (4 * k) = 1 → t = 1 ∨ t = -1 := by
    intro t ht
    have h2 : |t| ^ (4 * k) = 1 := by rw [pow_abs, ht, abs_one]
    have h1 : |t| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg t) (by omega)).1 h2
    exact eq_or_eq_neg_of_abs_eq h1
  constructor
  · intro h
    by_cases hx : x ^ k = 0
    · have x0 : x = 0 := (pow_eq_zero_iff (by omega)).1 hx
      left
      refine ⟨x0, key y ?_⟩
      rw [x0, zero_pow (by omega), zero_add] at h
      exact h
    · by_cases hy : y ^ k = 0
      · have y0 : y = 0 := (pow_eq_zero_iff (by omega)).1 hy
        right
        refine ⟨y0, key x ?_⟩
        rw [y0, zero_pow (by omega), add_zero] at h
        exact h
      · exfalso
        apply F (x ^ k) (y ^ k) 1 hx hy one_ne_zero
        rw [← pow_mul, ← pow_mul, one_pow, mul_comm k 4]
        exact h
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · rw [zero_pow (by omega), one_pow, zero_add]
    · rw [zero_pow (by omega), hev.neg_one_pow, zero_add]
    · rw [zero_pow (by omega), one_pow, add_zero]
    · rw [zero_pow (by omega), hev.neg_one_pow, add_zero]
