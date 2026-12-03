import OMAStatements.S_mo_236505
import Mathlib

/-!
Take p the permutation histogram with mass 1/4 on the cells (0,1), (1,3), (2,0), (3,2): its
correlation is 0 and its mutual information is log 4. Take q with mass 5/32 on the diagonal and
1/32 off it: its correlation is 15/32 and its mutual information is
(5/8) log (5/2) - (3/8) log 2, which is smaller than log 4.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236505.main := by
  have l1 : Real.log (5 / 2) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have l4 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  refine ⟨⟨![![0, 1 / 4, 0, 0], ![0, 0, 0, 1 / 4], ![1 / 4, 0, 0, 0],
      ![0, 0, 1 / 4, 0]], ?_, ?_, ?_⟩,
    ⟨![![5 / 32, 1 / 32, 1 / 32, 1 / 32], ![1 / 32, 5 / 32, 1 / 32, 1 / 32],
      ![1 / 32, 1 / 32, 5 / 32, 1 / 32], ![1 / 32, 1 / 32, 1 / 32, 5 / 32]], ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i
    fin_cases i <;>
      norm_num [Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  · intro j
    fin_cases j <;>
      norm_num [Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i
    fin_cases i <;>
      norm_num [Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  · intro j
    fin_cases j <;>
      norm_num [Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  · norm_num [OMA.S_mo_236505.correlation, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three]
  · norm_num [OMA.S_mo_236505.correlation, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three]
  · norm_num [OMA.S_mo_236505.mutualInformation, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three]
    linarith
