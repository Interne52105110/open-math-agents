import OMAStatements.S_mo_473003
import Mathlib

/-!
Compute the determinants and entries using the addition formulas, then multiply the constant generators directly.
-/

open OMA.S_mo_473003 in
theorem OMA.solution : type_of% @OMA.S_mo_473003.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · simp [matA, Matrix.det_fin_two, ← Real.exp_add]
    · simpa [matB, Matrix.det_fin_two, sq] using Real.cosh_sq_sub_sinh_sq t
    · simp [matK, Matrix.det_fin_two]
      linear_combination Real.sin_sq_add_cos_sq t
  · intro s t
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matA, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add, mul_comm]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matB, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add, add_comm]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matK, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
  · refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [genA, genB, genK, Matrix.mul_apply, Fin.sum_univ_two]
