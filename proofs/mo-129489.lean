import OMAStatements.S_mo_129489
import Mathlib

/-!
Use the matrix unit basis. Each diagonal coordinate of the double commutator has two product terms and two mixed terms. The latter sum to products of traces.
-/

open OMA.S_mo_129489 in
theorem OMA.solution : type_of% @OMA.S_mo_129489.main := by
  intro R _ n X Y hx hy
  let B := Matrix.stdBasis R (Fin n) (Fin n)
  have coord (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) : B.repr M (i,j) = M i j := by
    simp [B, Matrix.stdBasis]
  have mix (A D : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
      (A * Matrix.single i j (1 : R) * D) i j = A i i * D j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_single_apply_same, mul_one]
    · intro b _ hb
      rw [Matrix.mul_single_apply_of_ne (1 : R) i j i b hb A, zero_mul]
    · simp
  have diag (i j : Fin n) :
      (LinearMap.toMatrix B B (ad X ∘ₗ ad Y)) (i,j) (i,j) =
        (X*Y) i i - X i i * Y j j - (Y i i * X j j - (Y*X) j j) := by
    rw [LinearMap.toMatrix_apply, coord]
    change (X * (Y * B (i,j) - B (i,j) * Y) - (Y * B (i,j) - B (i,j) * Y) * X) i j = _
    unfold B
    rw [Matrix.stdBasis_eq_single, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc X _ Y,
      mul_assoc (Matrix.single i j 1) Y X]
    simp only [Matrix.sub_apply, mix, Matrix.mul_single_apply_same, Matrix.single_mul_apply_same,
      mul_one, one_mul]
  rw [LinearMap.trace_eq_matrix_trace R B, Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, diag, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Matrix.trace, Matrix.diag_apply] at hx hy
  have he := Matrix.trace_mul_comm X Y
  simp only [Matrix.trace, Matrix.diag_apply] at he ⊢
  rw [hx, hy, ← he]
  ring
