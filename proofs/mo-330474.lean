import OMAStatements.S_mo_330474
import Mathlib

/-!
The first identity is a ring identity (the norm is multiplicative on Gaussian integers).
For the bound, m^2+n^2 is a positive integer, hence at least 1. For injectivity, the identity
gives (a^2+b^2)(m^2+n^2) = 0 with a^2+b^2 > 0, so m^2+n^2 = 0 and m = n = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have h1 : ∀ m n : ℤ, (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2) := fun m n => by ring
  have hab' : 0 < a^2+b^2 := by
    rcases hab with h | h
    · linarith [sq_pos_of_ne_zero h, sq_nonneg b]
    · linarith [sq_pos_of_ne_zero h, sq_nonneg a]
  refine ⟨h1, fun m n hmn => ?_, fun m n e1 e2 => ?_⟩
  · rw [h1]
    have hpos : 0 < m^2+n^2 := by
      rcases hmn with h | h
      · linarith [sq_pos_of_ne_zero h, sq_nonneg n]
      · linarith [sq_pos_of_ne_zero h, sq_nonneg m]
    have hp : (0:ℤ) + 1 ≤ m^2+n^2 := Int.add_one_le_of_lt hpos
    nlinarith [mul_nonneg hab'.le (sub_nonneg.2 hp)]
  · have h2 : (a^2+b^2)*(m^2+n^2) = 0 := by
      have := h1 m n
      rw [e1, e2] at this
      linarith
    have h0 : m^2+n^2 = 0 := (mul_eq_zero.1 h2).resolve_left hab'.ne'
    have hm : m^2 = 0 := by linarith [sq_nonneg m, sq_nonneg n]
    have hn : n^2 = 0 := by linarith [sq_nonneg m, sq_nonneg n]
    exact ⟨(pow_eq_zero_iff two_ne_zero).1 hm, (pow_eq_zero_iff two_ne_zero).1 hn⟩
