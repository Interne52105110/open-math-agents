import OMAStatements.S_mo_269421
import Mathlib

/-!
Both matrices are diagonal with entries ±1: they are symmetric, square to the identity, and their
determinants are the products of the diagonal entries.
-/

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  intro R S
  have hR : R = Matrix.diagonal ![1, -1] := rfl
  have hS : S = Matrix.diagonal ![-1, 1, 1] := rfl
  have hRt : R.transpose = R := by rw [hR, Matrix.diagonal_transpose]
  have hSt : S.transpose = S := by rw [hS, Matrix.diagonal_transpose]
  have hRR : R * R = 1 := by
    rw [hR, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  have hSS : S * S = 1 := by
    rw [hS, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  have hdR : R.det = -1 := by
    rw [hR, Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  have hdS : S.det = -1 := by
    rw [hS, Matrix.det_diagonal, Fin.prod_univ_three]
    simp
  refine ⟨by rw [hRt, hRR], by rw [hSt, hSS], hRR, hSS, hdR, hdS, ?_⟩
  rw [hdR, hdS]
  norm_num
