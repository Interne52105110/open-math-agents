import OMAStatements.S_mo_81417
import Mathlib

/-!
Compute entries in dimension two. The two off-diagonal factors preserve their product.
-/

theorem OMA.solution : type_of% @OMA.S_mo_81417.main := by
  intro N hN
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hn]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hn]
  · intro a b c d h
    refine ⟨?_, ?_, ⟨c, rfl⟩⟩
    · ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
    · simp [Matrix.det_fin_two] at h ⊢
      linear_combination h
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
