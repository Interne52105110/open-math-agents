import OMAStatements.S_mo_471361
import Mathlib

/-!
Forward: substitute the square form and check the identities by `ring`, splitting on `x = 0`.
Backward: when `a ≠ 0` take a square root `x` of `a`, `y = b / (2x)` and
`z = (4ac - b^2) / (8x^3)`; the three remaining equations follow after clearing denominators.
When `a = b = 0` take square roots `y` of `c` and `z0` of `e`; then `d = ± 2 y z0` and the
sign is absorbed in `z`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_471361.main := by
  intro K _ _ _ a b c d e
  constructor
  · rintro ⟨x, y, z, rfl, rfl, rfl, rfl, rfl⟩
    by_cases hx : x = 0
    · right
      subst hx
      exact ⟨by ring, by ring, by ring⟩
    · left
      exact ⟨pow_ne_zero 2 hx, by ring, by ring⟩
  · rintro (⟨ha, h1, h2⟩ | ⟨rfl, rfl, h⟩)
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_eq_mul_self a
      subst hx
      have hx0 : x ≠ 0 := fun h0 => ha (by rw [h0, mul_zero])
      have h2x : (2 : K) * x ≠ 0 := mul_ne_zero two_ne_zero hx0
      have h8x : (8 : K) * x ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hx0)
      have hy : 2 * x * (b * (2 * x)⁻¹) = b := by
        rw [show 2 * x * (b * (2 * x)⁻¹) = b * ((2 * x) * (2 * x)⁻¹) by ring,
          mul_inv_cancel₀ h2x, mul_one]
      have hz : 8 * x ^ 3 * ((4 * (x * x) * c - b ^ 2) * (8 * x ^ 3)⁻¹)
          = 4 * (x * x) * c - b ^ 2 := by
        rw [show 8 * x ^ 3 * ((4 * (x * x) * c - b ^ 2) * (8 * x ^ 3)⁻¹)
            = (4 * (x * x) * c - b ^ 2) * ((8 * x ^ 3) * (8 * x ^ 3)⁻¹) by ring,
          mul_inv_cancel₀ h8x, mul_one]
      generalize b * (2 * x)⁻¹ = y at hy
      generalize (4 * (x * x) * c - b ^ 2) * (8 * x ^ 3)⁻¹ = z at hz
      have h4 : (4 : K) * x ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)
      have h8 : (8 : K) * x ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hx0)
      have h64 : (64 : K) * x ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 hx0)
      refine ⟨x, y, z, by ring, hy.symm, ?_, ?_, ?_⟩
      · apply mul_left_cancel₀ h4
        linear_combination (-1 : K) * hz - (2 * x * y + b) * hy
      · apply mul_left_cancel₀ h8
        linear_combination h1 - (8 * x ^ 3 * z) * hy - b * hz
      · apply mul_left_cancel₀ h64
        linear_combination h2 - (8 * x ^ 3 * z + (4 * (x * x) * c - b ^ 2)) * hz
    · obtain ⟨y, hy⟩ := IsAlgClosed.exists_eq_mul_self c
      obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_eq_mul_self e
      subst hy
      subst hz0
      have hprod : (d - 2 * y * z0) * (d + 2 * y * z0) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp hprod with h1 | h1
      · exact ⟨0, y, z0, by ring, by ring, by ring, by linear_combination h1, by ring⟩
      · exact ⟨0, y, -z0, by ring, by ring, by ring, by linear_combination h1, by ring⟩
