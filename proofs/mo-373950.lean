import OMAStatements.S_mo_373950
import Mathlib

/-!
The matrix with both rows equal to `w` has trace `w 0 + w 1` and determinant `0`, so for
weights summing to `1` its characteristic polynomial is always `X² - X`. Take the points
`0, 1` twice, with weights `(1/3, 2/3)` and `(1/2, 1/2)`: no permutation matches the weights.
-/

theorem OMA.solution : type_of% @OMA.S_mo_373950.main := by
  have ht : ∀ u : Fin 2 → ℝ, (OMA.S_mo_373950.integralMatrix u).trace = u 0 + u 1 :=
    fun u => Matrix.trace_fin_two _
  have hd : ∀ u : Fin 2 → ℝ, (OMA.S_mo_373950.integralMatrix u).det = 0 := fun u => by
    rw [Matrix.det_fin_two]
    show u 0 * u 1 - u 1 * u 0 = 0
    ring
  have s1 : (![1 / 3, 2 / 3] : Fin 2 → ℝ) 0 + (![1 / 3, 2 / 3] : Fin 2 → ℝ) 1 = 1 := by
    norm_num
  have s2 : (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 + (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 = 1 := by
    norm_num
  have hinj : Function.Injective (![0, 1] : Fin 2 → ℝ) := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; norm_num)
  refine ⟨![0, 1], ![0, 1], ![1 / 3, 2 / 3], ![1 / 2, 1 / 2], hinj, hinj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · rw [Fin.sum_univ_two]
    exact s1
  · rw [Fin.sum_univ_two]
    exact s2
  · rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, ht, ht, hd, hd, s1, s2]
  · rintro ⟨e, he, -⟩
    have h0 := he 0
    have hv : ∀ k : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) k = 1 / 2 := fun k => by
      fin_cases k <;> rfl
    rw [hv] at h0
    norm_num at h0
