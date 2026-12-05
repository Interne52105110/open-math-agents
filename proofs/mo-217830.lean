import OMAStatements.S_mo_217830
import Mathlib

/-!
det A = det Aᵀ = det (-A) = (-1)^(2k+1) det A = - det A, hence det A = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have h1 : A.det = (-A).det := by rw [← h, Matrix.det_transpose]
  have h2 : ((-1 : ℝ)) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
  rw [Matrix.det_neg, Fintype.card_fin, h2] at h1
  linarith
