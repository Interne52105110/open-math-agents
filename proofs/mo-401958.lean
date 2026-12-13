import OMAStatements.S_mo_401958
import Mathlib

/-!
Bound (x+y)^n times arbitrary powers of x and y uniformly by induction on n.
The ultrametric inequality keeps the same bound after distributing one factor.
-/

theorem OMA.solution : type_of% @OMA.S_mo_401958.main := by
  intro A _ hu
  let S : Subring A := {
    carrier := {x | ∃ C : ℝ, ∀ n : ℕ, ‖x ^ n‖ ≤ C}
    zero_mem' := by
      refine ⟨‖(1 : A)‖, ?_⟩
      intro n
      cases n with
      | zero => simp
      | succ n => simp [pow_succ]
    one_mem' := ⟨‖(1 : A)‖, fun n => by simp⟩
    neg_mem' := by
      rintro x ⟨C, hC⟩
      refine ⟨C, fun n => ?_⟩
      rcases Nat.even_or_odd n with he | ho
      · rw [he.neg_pow]
        exact hC n
      · rw [ho.neg_pow, norm_neg]
        exact hC n
    mul_mem' := by
      rintro x y ⟨C, hC⟩ ⟨D, hD⟩
      refine ⟨C * D, fun n => ?_⟩
      rw [mul_pow]
      exact (norm_mul_le _ _).trans (mul_le_mul (hC n) (hD n) (norm_nonneg _)
        ((norm_nonneg _).trans (hC n)))
    add_mem' := by
      rintro x y ⟨C, hC⟩ ⟨D, hD⟩
      have aux (n i j : ℕ) : ‖(x + y) ^ n * x ^ i * y ^ j‖ ≤ C * D := by
        induction n generalizing i j with
        | zero =>
          rw [pow_zero, one_mul]
          exact (norm_mul_le _ _).trans (mul_le_mul (hC i) (hD j) (norm_nonneg _)
            ((norm_nonneg _).trans (hC i)))
        | succ n ih =>
          rw [show (x + y) ^ (n + 1) * x ^ i * y ^ j =
            (x + y) ^ n * x ^ (i + 1) * y ^ j + (x + y) ^ n * x ^ i * y ^ (j + 1) by ring]
          exact (hu _ _).trans (max_le (ih _ _) (ih _ _))
      exact ⟨C * D, fun n => by simpa using aux n 0 0⟩
  }
  exact ⟨S, rfl⟩
