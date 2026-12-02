import OMAStatements.S_mo_309980
import Mathlib

/-!
The statement is false for a non-symmetric matrix. Take `A = !![0, 0, 1; 1, 0, 1; 2, 1, 0]` (non-negative
entries, zero diagonal, determinant `1`). Then `x = (0, 1, 1)` is non-negative with `A x = (1, 1, 1)`, and
`y = (-1, 2, 0)` has sum `1` with `A y = (0, -1, 0)`, so `-A y` is non-negative: both alternatives hold at
the same time.
-/

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309980.main) := by
  intro h
  have h3 := h 3 !![0, 0, 1; 1, 0, 1; 2, 1, 0]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by intro i; fin_cases i <;> simp)
    (by
      rw [Matrix.det_fin_three]
      show (0 : ℝ) * 0 * 0 - 0 * 1 * 1 - 0 * 1 * 0 + 0 * 1 * 2 + 1 * 1 * 1 - 1 * 0 * 2 ≠ 0
      norm_num)
  have hx : ∃ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) ∧
      !![(0 : ℝ), 0, 1; 1, 0, 1; 2, 1, 0] *ᵥ x = fun _ => 1 := by
    refine ⟨![0, 1, 1], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine h3.mp hx ⟨![-1, 2, 0], ?_, ?_⟩
  · norm_num [Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
