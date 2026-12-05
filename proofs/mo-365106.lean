import OMAStatements.S_mo_365106
import Mathlib

/-!
Direct entrywise computation: X sends e0 to e1 to e3 and Y sends e0 to e2 to e3, so
X^2 = Y^2 is the elementary matrix E_{3,0}, while XY = YX = X^3 = Y^3 = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  intro X Y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Y, sq, Matrix.mul_apply, Fin.sum_univ_four]
  · intro h
    have h30 := congrFun (congrFun h 3) 0
    simp [X, sq, Matrix.mul_apply, Fin.sum_univ_four] at h30
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [X, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
