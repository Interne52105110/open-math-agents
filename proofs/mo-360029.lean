import OMAStatements.S_mo_360029
import Mathlib

/-!
The sum is the Jacobi sum of the character with itself. If the square of the character is trivial,
Mathlib's `jacobiSum_nontrivial_inv` gives minus the value at `-1`, and `-1` is a square in a field
of order `p ^ 2`. Otherwise this is `jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_360029.main := by
  intro p F _ _ _ hcard χ hχ ψ
  change jacobiSum χ χ = _
  split_ifs with h
  · have hinv : χ = χ⁻¹ := eq_inv_of_mul_eq_one_left h
    have hJ := jacobiSum_nontrivial_inv hχ
    rw [← hinv] at hJ
    have hdec : ∀ r : ℕ, r < 4 → r * r % 4 ≠ 3 := by decide
    have h4 : p * p % 4 ≠ 3 := by
      rw [Nat.mul_mod]
      exact hdec _ (Nat.mod_lt _ (by norm_num))
    obtain ⟨c, hc⟩ := FiniteField.isSquare_neg_one_iff.mpr (by rw [hcard, pow_two]; exact h4)
    have hc0 : IsUnit c := by
      rw [isUnit_iff_ne_zero]
      rintro rfl
      simp at hc
    have h1 : χ (-1) = 1 := by
      rw [hc, map_mul, ← MulChar.mul_apply, h, MulChar.one_apply hc0]
    rw [hJ, h1]
  · rw [pow_two]
    exact jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
