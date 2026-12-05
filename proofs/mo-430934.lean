import OMAStatements.S_mo_430934
import Mathlib

/-!
Expand both determinants with the explicit 3-by-3 formula. The first is a polynomial
identity (the Hankel matrix has rank at most two), closed by ring; the second is
the anti-diagonal permutation matrix, of determinant -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430934.main := by
  refine ⟨fun a b s t u v => ?_, ?_⟩
  · rw [OMA.S_mo_430934.hankel, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const]
    ring
  · rw [OMA.S_mo_430934.hankel, Matrix.det_fin_three]
    simp
