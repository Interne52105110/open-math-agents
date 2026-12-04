import OMAStatements.S_mo_314498
import Mathlib

/-!
Over `ℚ` a sum of squares vanishes only if every term does, so the rational common zero is the
origin. The complex point `(1, i, -1, -i, 0)` has `∑ z² = 2 + 2 i² = 0` and
`∑ z³ = 1 + i³ - 1 - i³ = 0`, and its first coordinate is `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_314498.main := by
  constructor
  · rintro x ⟨h2, -⟩
    funext i
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h2 i
      (Finset.mem_univ i)
    exact (pow_eq_zero_iff two_ne_zero).mp h
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_five]
      show (1 : ℂ) ^ 2 + Complex.I ^ 2 + (-1) ^ 2 + (-Complex.I) ^ 2 + 0 ^ 2 = 0
      linear_combination 2 * Complex.I_sq
    · rw [Fin.sum_univ_five]
      show (1 : ℂ) ^ 3 + Complex.I ^ 3 + (-1) ^ 3 + (-Complex.I) ^ 3 + 0 ^ 3 = 0
      ring
    · show (1 : ℂ) ≠ 0
      exact one_ne_zero
