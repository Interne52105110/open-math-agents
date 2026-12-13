import OMAStatements.S_mo_311595
import Mathlib

/-!
Compute the characteristic polynomial from the trace and determinant.
The second diagonal entry of X lies between zero and one half and
makes the two off-diagonal terms in the Lyapunov sum cancel.
-/

open OMA.S_mo_311595 in
theorem OMA.solution : type_of% @OMA.S_mo_311595.main := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : A.trace = -1 := by
    norm_num [A, Matrix.trace, Fin.sum_univ_two]
  have hd : A.det = (1 / 2 : ℝ)^2 := by
    norm_num [A, Matrix.det_fin_two]
    nlinarith
  have psd (M : Matrix (Fin 2) (Fin 2) ℝ) (h₀ : 0 ≤ M 0 0) (h₁ : 0 ≤ M 1 1)
      (h₂ : M 0 1 = 0) (h₃ : M 1 0 = 0) : M.PosSemidef := by
    have e : M = Matrix.diagonal (fun i => M i i) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h₂, h₃]
    rw [e, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  have hp : 0 < 2 * (Real.sqrt 3 + 2) := by positivity
  have hl : 0 ≤ -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) := by
    rw [neg_nonneg, div_le_iff₀ hp]
    nlinarith
  have hu : -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) ≤ 1 / 2 := by
    rw [← neg_div, div_le_iff₀ hp]
    linarith [Real.sqrt_nonneg 3]
  refine ⟨ht, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two, ht, hd, show (-1 : ℝ) = -(1 / 2 + 1 / 2) by norm_num,
      map_neg, map_add, map_pow]
    ring
  · apply psd
    · norm_num [X]
    · exact hl
    · rfl
    · rfl
  · apply psd <;>
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.transpose_apply] <;>
      norm_num [A, X] <;> field_simp <;> ring
  · apply psd
    · norm_num [X]
    · simpa [X] using sub_nonneg.mpr hu
    · norm_num [X]
    · norm_num [X]
  · norm_num [A, X, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
