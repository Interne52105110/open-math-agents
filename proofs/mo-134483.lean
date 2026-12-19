import OMAStatements.S_mo_134483
import Mathlib

/-!
Multiply by the rational inverse of n: v = (1/n) • (n • v) = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134483.main := by
  intro V _ _ n v hn h
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  calc v = ((n : ℚ)⁻¹ * (n : ℚ)) • v := by rw [inv_mul_cancel₀ hq, one_smul]
    _ = (n : ℚ)⁻¹ • ((n : ℚ) • v) := mul_smul _ _ _
    _ = 0 := by rw [Nat.cast_smul_eq_nsmul, h, smul_zero]
