import OMAStatements.S_mo_403457
import Mathlib

/-!
In dimension two the determinant and orthogonality give the usual rotation
matrix form. In dimension three a half turn and a cyclic permutation fail to commute.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_403457.main := by
  constructor
  · intro A B
    obtain ⟨ha, ha', _⟩ := mem_specialOrthogonalGroup_fin_two_iff.mp A.property
    obtain ⟨hb, hb', _⟩ := mem_specialOrthogonalGroup_fin_two_iff.mp B.property
    apply Subtype.ext
    change A.val * B.val = B.val * A.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, ha, ha', hb, hb'] <;> ring
  · let A : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0; 0,-1,0; 0,0,-1]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,0; 0,0,1; 1,0,0]
    have hA : A ∈ specialOrthogonalGroup (Fin 3) ℝ := by
      rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> norm_num [A, mul_apply, Fin.sum_univ_succ, one_apply]
      · rw [det_fin_three]
        change (1 : ℝ) * (-1) * (-1) - 1 * 0 * 0 - 0 * 0 * (-1) +
          0 * 0 * 0 + 0 * 0 * 0 - 0 * (-1) * 0 = 1
        norm_num
    have hB : B ∈ specialOrthogonalGroup (Fin 3) ℝ := by
      rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> norm_num [B, mul_apply, Fin.sum_univ_succ, one_apply]
      · rw [det_fin_three]
        change (0 : ℝ) * 0 * 0 - 0 * 1 * 0 - 1 * 0 * 0 +
          1 * 1 * 1 + 0 * 0 * 0 - 0 * 0 * 1 = 1
        norm_num
    refine ⟨⟨A, hA⟩, ⟨B, hB⟩, fun h => ?_⟩
    have e : (A * B) 0 1 = (B * A) 0 1 :=
      congrArg (fun M : specialOrthogonalGroup (Fin 3) ℝ => M.val 0 1) h
    norm_num [A, B, mul_apply, Fin.sum_univ_succ] at e
