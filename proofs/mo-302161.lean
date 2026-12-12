import OMAStatements.S_mo_302161
import Mathlib

/-!
Cancel the two powers using scalar multiples of the partial derivatives.
In the cusp ring the square of X squared divides the square of X cubed,
but divisibility before squaring would put X in the ring.
-/

open OMA.S_mo_302161 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_302161.main := by
  constructor
  · intro K _ _ t ht
    let f : K →+* K[X][X] := C.comp C
    have h2 : f ((2 : K)⁻¹) * 2 = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg f (inv_mul_cancel₀ (show (2 : K) ≠ 0 by norm_num))
    have h3 : f ((3 : K)⁻¹) * 3 = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg f (inv_mul_cancel₀ (show (3 : K) ≠ 0 by norm_num))
    have ht' : f t⁻¹ * C (C t) = 1 := by
      change f t⁻¹ * f t = 1
      rw [← map_mul, inv_mul_cancel₀ ht, map_one]
    refine ⟨-f t⁻¹, f t⁻¹ * f ((3 : K)⁻¹) * C X, f t⁻¹ * f ((2 : K)⁻¹) * X, ?_⟩
    rw [map_pow, map_pow]
    linear_combination ht' - f t⁻¹ * C X ^ 3 * h3 + f t⁻¹ * X ^ 2 * h2
  · intro h
    let a : CuspRing := ⟨X^2, by change (X^2 : ℂ[X]).coeff 1 = 0; simp [coeff_X_pow]⟩
    let b : CuspRing := ⟨X^3, by change (X^3 : ℂ[X]).coeff 1 = 0; simp [coeff_X_pow]⟩
    have hd : a^2 ∣ b^2 := by
      refine ⟨a, Subtype.ext ?_⟩
      change ((X : ℂ[X])^3)^2 = (X^2)^2 * X^2
      ring
    obtain ⟨c,hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ (0 : ℕ))).mp hd
    have he : (X : ℂ[X])^3 = X^2 * c.val := congrArg Subtype.val hc
    rw [pow_succ] at he
    have hx := mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℂ))) he
    have hz : c.val.coeff 1 = 0 := c.property
    rw [← hx] at hz
    simp at hz
