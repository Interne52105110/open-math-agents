import OMAStatements.S_mo_341995
import Mathlib

/-!
The terms are the powers of `x y t`, so this is the finite geometric sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_341995.main := by
  intro x y t m
  have h : ∀ k : ℕ, x ^ k * y ^ k * t ^ k = (x * y * t) ^ k := fun k => by
    rw [mul_pow, mul_pow]
  simp only [h]
  exact mul_neg_geom_sum (x * y * t) (m + 1)
