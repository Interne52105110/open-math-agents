import OMAStatements.S_mo_22420
import Mathlib

/-!
Split both finite ranges and expand the determinants, using one
Laplace expansion in dimension four. The closed Catalan formula
reduces all remaining entries to integer arithmetic.
-/

open OMA.S_mo_22420 in
theorem OMA.solution : type_of% @OMA.S_mo_22420.main := by
  intro n hn p hp
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  have h := Finset.mem_range.mp hp
  have hn' : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hn' with rfl | rfl | rfl | rfl
  · rw [Matrix.det_fin_one, Matrix.det_fin_one]
    simp only [Matrix.of_apply, a, catalan_eq_centralBinom_div]
    rcases hp' with rfl | rfl | rfl | rfl <;> decide +kernel
  · rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, a, catalan_eq_centralBinom_div]
    rcases hp' with rfl | rfl | rfl | rfl <;> decide +kernel
  · rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Matrix.of_apply, a, catalan_eq_centralBinom_div]
    rcases hp' with rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [Matrix.det_succ_row_zero (n := 3)]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, a,
      catalan_eq_centralBinom_div]
    rcases hp' with rfl | rfl | rfl | rfl <;> decide +kernel
