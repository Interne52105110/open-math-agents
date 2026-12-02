import OMAStatements.S_mo_65664
import Mathlib

/-!
Lagrange's four-square theorem (`Nat.sum_four_squares`) applied to `n.toNat`; conversely a sum of squares is nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_65664.main := by
  intro n
  constructor
  · intro hn
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n.toNat
    refine ⟨a, b, c, d, ?_⟩
    have h2 := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h2
    rw [h2, Int.toNat_of_nonneg hn]
  · rintro ⟨a, b, c, d, rfl⟩
    positivity
