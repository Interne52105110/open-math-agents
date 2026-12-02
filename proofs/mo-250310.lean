import OMAStatements.S_mo_250310
import Mathlib

/-!
Entrywise, `W j k = ∑ i, α i * (H j i * conj (H k i))`, which is `H * diagonal α * Hᴴ`. The characteristic
polynomials follow from the rectangular version of `charpoly (A B) = X ^ (n - r) * charpoly (B A)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250310.main := by
  intro n r hr H α
  have hW : (∑ i : Fin r, α i • Matrix.vecMulVec (fun j => H j i) (fun j => star (H j i))) =
      H * Matrix.diagonal α * H.conjTranspose := by
    ext j k
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply, smul_eq_mul]
    ring
  have hc : Fintype.card (Fin r) ≤ Fintype.card (Fin n) := by simpa using hr
  refine ⟨hW, ?_, ?_⟩
  · show (∑ i : Fin r, α i • Matrix.vecMulVec (fun j => H j i) (fun j => star (H j i))).charpoly = _
    rw [hW, Matrix.mul_assoc, Matrix.charpoly_mul_comm_of_le H (Matrix.diagonal α * H.conjTranspose) hc,
      Matrix.mul_assoc]
    simp
  · rw [Matrix.charpoly_mul_comm_of_le H H.conjTranspose hc]
    simp
