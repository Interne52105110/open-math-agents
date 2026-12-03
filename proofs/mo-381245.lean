import OMAStatements.S_mo_381245
import Mathlib

/-!
Pick a nonsquare residue `b` and lift it to `a`. The quartic `a X^4 + p^2` is separable by the
Bezout identity `f - (X / 4) f' = p^2`. If `a x^4 + p^2 = y^2` with `x` integral then `y` is
integral, and reducing mod `p` gives `b t^4 = s^2`, so `t = 0` since `b` is not a square.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_381245.main := by
  intro p _ hp
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare hp2
  obtain ⟨a, hta⟩ : ∃ a : ℤ_[p], PadicInt.toZMod a = b :=
    ⟨_, by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have ha0 : a ≠ 0 := by
    intro h
    apply hb
    rw [← hta, h, map_zero]
    exact IsSquare.zero
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hfq : Polynomial.map (algebraMap ℤ_[p] ℚ_[p]) (OMA.S_mo_381245.quartic p a)
      = C (a : ℚ_[p]) * X ^ 4 + C ((p : ℚ_[p]) ^ 2) := by
    simp [OMA.S_mo_381245.quartic]
  refine ⟨a, ?_, ?_⟩
  · rw [hta]; exact hb
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_381245.quartic
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X_pow 4 a ha0]
  · rw [hfq, Polynomial.separable_def]
    have hd : derivative (C (a : ℚ_[p]) * X ^ 4 + C ((p : ℚ_[p]) ^ 2))
        = C ((a : ℚ_[p]) * 4) * X ^ 3 := by
      rw [derivative_add, derivative_C_mul_X_pow, derivative_C, add_zero]
      norm_num
    rw [hd]
    refine ⟨C (((p : ℚ_[p]) ^ 2)⁻¹), -(C (((p : ℚ_[p]) ^ 2)⁻¹ * 4⁻¹) * X), ?_⟩
    have h1 : (C (((p : ℚ_[p]) ^ 2)⁻¹) : ℚ_[p][X]) * C ((p : ℚ_[p]) ^ 2) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ (pow_ne_zero 2 hpq), C_1]
    have h4 : (4 : ℚ_[p]) ≠ 0 := by norm_num
    have h2 : (C (((p : ℚ_[p]) ^ 2)⁻¹ * 4⁻¹) : ℚ_[p][X]) * C ((a : ℚ_[p]) * 4)
        = C (((p : ℚ_[p]) ^ 2)⁻¹) * C (a : ℚ_[p]) := by
      rw [← C_mul, ← C_mul]
      congr 1
      linear_combination (((p : ℚ_[p]) ^ 2)⁻¹ * (a : ℚ_[p])) * inv_mul_cancel₀ h4
    linear_combination h1 - X ^ 4 * h2
  · rw [hfq]; simp
  · intro x y h
    rw [hfq] at h
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, PadicInt.algebraMap_apply] at h
    have hz : ((a * x ^ 4 + (p : ℤ_[p]) ^ 2 : ℤ_[p]) : ℚ_[p]) = y ^ 2 := by
      rw [← h]; push_cast; rfl
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, ← hz]
      exact PadicInt.norm_le_one _
    have hy : ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
    let y' : ℤ_[p] := ⟨y, hy⟩
    have hz' : a * x ^ 4 + (p : ℤ_[p]) ^ 2 = y' ^ 2 := by
      apply Subtype.ext
      rw [hz, PadicInt.coe_pow]
    have hm := congrArg PadicInt.toZMod hz'
    rw [map_add, map_mul, map_pow, map_pow, map_pow, map_natCast, ZMod.natCast_self, hta] at hm
    by_contra hx
    apply hb
    refine ⟨PadicInt.toZMod y' / (PadicInt.toZMod x) ^ 2, ?_⟩
    have h3 : (PadicInt.toZMod x) ^ 2 * ((PadicInt.toZMod x) ^ 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero 2 hx)
    linear_combination (((PadicInt.toZMod x) ^ 2)⁻¹) ^ 2 * hm
      - b * (1 + (PadicInt.toZMod x) ^ 2 * ((PadicInt.toZMod x) ^ 2)⁻¹) * h3
