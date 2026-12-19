import OMAStatements.S_mo_67270
import Mathlib

/-!
Take the permutation matrix of `(i, 0) ↦ (i + 1, 0)`, `(i, 1) ↦ (i + 2, 1)` on `ℤ/4 × ℤ/2`: the
diagonal blocks are zero, every block has at most one nonzero entry (so its determinant is zero),
and the transpose is the inverse.
-/

theorem OMA.solution : type_of% @OMA.S_mo_67270.main := by
  let A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ := fun p q =>
    if p.2 = q.2 ∧ q.1 = p.1 + (if p.2 = 0 then 1 else 2) then 1 else 0
  refine ⟨A, A.transpose, ?_, ?_, ?_⟩
  · decide +kernel
  · intro i j
    have key : ∀ i j : Fin 4,
        A (i, 0) (j, 0) * A (i, 1) (j, 1) - A (i, 0) (j, 1) * A (i, 1) (j, 0) = 0 := by
      decide +kernel
    exact (Matrix.det_fin_two _).trans (key i j)
  · decide +kernel
