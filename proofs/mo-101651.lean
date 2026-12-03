import OMAStatements.S_mo_101651
import Mathlib

/-!
Cramer's rule. If `A x = c` then the determinant of `A` with column `j` replaced by `c` is
`det A * x j`, so its product with `det A` is `(det A) ^ 2 * x j ≥ 0`. Conversely
`x = (det A)⁻¹ • cramer A c` solves the system, and its coordinates are
`(det A * det (A with column j replaced by c)) * (det A)⁻¹ ^ 2 ≥ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_101651.main := by
  intro n M b i A c hA
  constructor
  · rintro ⟨x, hx, hx0⟩ j
    have h1 : (A.updateCol j c).det = A.det * x j := by
      rw [← Matrix.cramer_apply, ← hx, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [h1, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (hx0 j)
  · intro h
    refine ⟨A.det⁻¹ • Matrix.cramer A c, ?_, fun j => ?_⟩
    · rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
    · have h2 : (A.det⁻¹ • Matrix.cramer A c) j =
          (A.det * (A.updateCol j c).det) * (A.det⁻¹ * A.det⁻¹) := by
        rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, mul_comm A.det, mul_assoc,
          ← mul_assoc A.det, mul_inv_cancel₀ hA, one_mul, mul_comm]
      rw [h2]
      exact mul_nonneg (h j) (mul_self_nonneg _)
