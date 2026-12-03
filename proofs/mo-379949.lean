import OMAStatements.S_mo_379949
import Mathlib

/-!
Write `P = (Bᴴ B)⁻¹` and `Q = (C Cᴴ)⁻¹`, both Hermitian, and `X = Cᴴ Q P Bᴴ`. Then
`(B C) X = B P Bᴴ` and `X (B C) = Cᴴ Q C`, because `C Cᴴ Q = 1` and `P Bᴴ B = 1`. Both products are
Hermitian, and multiplying once more by `B C` or by `X` gives back `B C` and `X`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379949.main := by
  intro m n r _ _ _ _ _ _ B C hB hC
  have hP1 : (B.conjTranspose * B)⁻¹ * (B.conjTranspose * B) = 1 :=
    Matrix.nonsing_inv_mul _ hB
  have hQ1 : C * C.conjTranspose * (C * C.conjTranspose)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hC
  have hPh : ((B.conjTranspose * B)⁻¹).conjTranspose = (B.conjTranspose * B)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hQh : ((C * C.conjTranspose)⁻¹).conjTranspose = (C * C.conjTranspose)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hPn : ∀ Y : Matrix r n ℂ,
      (B.conjTranspose * B)⁻¹ * (B.conjTranspose * (B * Y)) = Y := fun Y => by
    rw [← Matrix.mul_assoc B.conjTranspose B Y,
      ← Matrix.mul_assoc (B.conjTranspose * B)⁻¹ (B.conjTranspose * B) Y, hP1, Matrix.one_mul]
  have hPm : ∀ Y : Matrix r m ℂ,
      (B.conjTranspose * B)⁻¹ * (B.conjTranspose * (B * Y)) = Y := fun Y => by
    rw [← Matrix.mul_assoc B.conjTranspose B Y,
      ← Matrix.mul_assoc (B.conjTranspose * B)⁻¹ (B.conjTranspose * B) Y, hP1, Matrix.one_mul]
  have hQn : ∀ Y : Matrix r n ℂ,
      C * (C.conjTranspose * ((C * C.conjTranspose)⁻¹ * Y)) = Y := fun Y => by
    rw [← Matrix.mul_assoc C.conjTranspose (C * C.conjTranspose)⁻¹ Y,
      ← Matrix.mul_assoc C (C.conjTranspose * (C * C.conjTranspose)⁻¹) Y,
      ← Matrix.mul_assoc C C.conjTranspose (C * C.conjTranspose)⁻¹, hQ1, Matrix.one_mul]
  have hQm : ∀ Y : Matrix r m ℂ,
      C * (C.conjTranspose * ((C * C.conjTranspose)⁻¹ * Y)) = Y := fun Y => by
    rw [← Matrix.mul_assoc C.conjTranspose (C * C.conjTranspose)⁻¹ Y,
      ← Matrix.mul_assoc C (C.conjTranspose * (C * C.conjTranspose)⁻¹) Y,
      ← Matrix.mul_assoc C C.conjTranspose (C * C.conjTranspose)⁻¹, hQ1, Matrix.one_mul]
  have hAX : B * C * (C.conjTranspose * (C * C.conjTranspose)⁻¹ * (B.conjTranspose * B)⁻¹ *
      B.conjTranspose) = B * ((B.conjTranspose * B)⁻¹ * B.conjTranspose) := by
    simp only [Matrix.mul_assoc]
    rw [hQm]
  have hXA : C.conjTranspose * (C * C.conjTranspose)⁻¹ * (B.conjTranspose * B)⁻¹ *
      B.conjTranspose * (B * C) = C.conjTranspose * ((C * C.conjTranspose)⁻¹ * C) := by
    simp only [Matrix.mul_assoc]
    rw [hPn]
  unfold OMA.S_mo_379949.IsMoorePenrose
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_assoc]
    rw [hQn, hPn]
  · simp only [Matrix.mul_assoc]
    rw [hQm, hPm]
  · rw [hAX, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hPh, Matrix.mul_assoc]
  · rw [hXA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hQh, Matrix.mul_assoc]
