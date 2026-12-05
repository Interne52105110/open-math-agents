import OMAStatements.S_mo_134452
import Mathlib

/-!
Take determinants: det of a diagonal matrix is the product of its entries, while the determinant
is multiplicative, so det(A B A⁻¹ B⁻¹) = det A det A⁻¹ det B det B⁻¹ = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134452.main := by
  intro n A B e hE
  have h := congrArg Matrix.det hE
  have hA : Matrix.det (A : Matrix (Fin n) (Fin n) ℂ) * Matrix.det (↑A⁻¹ : Matrix (Fin n) (Fin n) ℂ)
      = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hB : Matrix.det (B : Matrix (Fin n) (Fin n) ℂ) * Matrix.det (↑B⁻¹ : Matrix (Fin n) (Fin n) ℂ)
      = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_diagonal] at h
  rw [← h]
  linear_combination (Matrix.det (B : Matrix (Fin n) (Fin n) ℂ) *
    Matrix.det (↑B⁻¹ : Matrix (Fin n) (Fin n) ℂ)) * hA + hB
