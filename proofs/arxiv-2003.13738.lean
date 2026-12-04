import OMAStatements.S_arxiv_2003_13738
import Mathlib

/-!
With `s = p⁻¹ / c` and `φ = s • (M⁻¹)ᵀ`, the inverse of `φ` is `s⁻¹ • Mᵀ`, so
`p⁻¹ • φ⁻¹ = c • Mᵀ`. The determinant of the product is
`(det (1 - φ))⁻¹ * det (1 - c • Mᵀ)`, and `det (1 - c • Mᵀ) = det (1 - c • M)` by transposition.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13738.main := by
  intro K ι _ _ _ M p c hp hc hM _
  show _ = ((1 - (p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹ * (1 - p⁻¹ • ((p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹)).det
  have hs : p⁻¹ / c ≠ 0 := div_ne_zero (inv_ne_zero hp) hc
  have hφinv : ((p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹ = (p⁻¹ / c)⁻¹ • Mᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs, one_smul,
      ← Matrix.transpose_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM),
      Matrix.transpose_one]
  have hpc : p⁻¹ * (p⁻¹ / c)⁻¹ = c := by
    rw [inv_div, div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ (inv_ne_zero hp), mul_one]
  have hT : (1 - c • Mᵀ : Matrix ι ι K).det = (1 - c • M).det := by
    rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_transpose]
  rw [hφinv, smul_smul, hpc, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hT]
  unfold OMA.S_arxiv_2003_13738.eulerValue
  rw [div_eq_inv_mul]
