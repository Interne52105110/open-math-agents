import OMAStatements.S_mo_411906

/-!
The matrix `B = !![1, 0, 0; 0, 0, 0]` has rank one, so it lies in `cone` (take `z = 1`). It is not
in `proposed`, since for `B` the defining expression equals `1`.

Rank one: `B` is the product of a column and a row, so its rank is at most one; and
`!![1, 0] * B * !![1; 0; 0]` is the `1 × 1` identity matrix, so its rank is at least one.
-/

open OMA.S_mo_411906

namespace MO411906

/-- The witness. -/
def B : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0]

theorem rank_B : B.rank = 1 := by
  apply le_antisymm
  · have h : B = Matrix.vecMulVec ![1, 0] ![1, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, Matrix.vecMulVec_apply]
    rw [h]
    exact Matrix.rank_vecMulVec_le _ _
  · have h : (!![1, 0] : Matrix (Fin 1) (Fin 2) ℂ) * B * (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℂ)
        = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [B, Matrix.mul_apply, Fin.sum_univ_three]
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).rank = 1 := by
      rw [Matrix.rank_one, Fintype.card_fin]
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℂ).rank := h1.symm
      _ = ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℂ) * B
            * (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℂ)).rank := by rw [h]
      _ ≤ ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℂ) * B).rank := Matrix.rank_mul_le_left _ _
      _ ≤ B.rank := Matrix.rank_mul_le_right _ _

end MO411906

open MO411906 in
theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  intro h
  have hB : B ∈ cone := ⟨B, 1, rank_B, (one_smul _ _).symm⟩
  rw [← h] at hB
  have h2 : ((Complex.normSq (B 0 0) + Complex.normSq (B 0 1) +
      Complex.normSq (B 0 2) + Complex.normSq (B 1 0) : ℝ) : ℂ) + (B 1 1) ^ 2 + (B 1 2) ^ 2 = 0 := hB
  simp [B] at h2
