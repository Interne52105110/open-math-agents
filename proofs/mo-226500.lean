import OMAStatements.S_mo_226500
import Mathlib

/-!
The statement is false: for `a = (-1, 1, 1, 1)` the right-hand side is `-24`, but a square of a
real number is nonnegative.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_226500.main) := by
  rintro ⟨q, h⟩
  have h1 := h ![-1, 1, 1, 1]
  have h2 : (∏ i : Fin 4, ((![-1, 1, 1, 1] : Fin 4 → ℤ) i : ℝ)) = -1 := by
    rw [Fin.prod_univ_four]
    simp
  have h3 := sq_nonneg (q fun i => ((![-1, 1, 1, 1] : Fin 4 → ℤ) i : ℝ))
  rw [h1, h2] at h3
  norm_num at h3
