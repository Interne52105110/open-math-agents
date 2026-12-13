import OMAStatements.S_mo_364769
import Mathlib

/-!
Evaluate the four entries of each product directly.
The top left entry distinguishes the two proposed results.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364769.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have e := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at e
