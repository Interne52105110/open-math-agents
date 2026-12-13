import OMAStatements.S_mo_458650
import Mathlib

/-!
Split off the last index of the matrix product. Restriction to the original indices recovers every entry.
-/

open OMA.S_mo_458650 in
theorem OMA.solution : type_of% @OMA.S_mo_458650.main := by
  intro R _ k
  let ι : Matrix (Fin k) (Fin k) R →ₗ[R] Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    { toFun := padMatrix
      map_add' := by
        intro A B
        ext i j
        by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
          simp [padMatrix, hi, hj]
      map_smul' := by
        intro r A
        ext i j
        by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
          simp [padMatrix, hi, hj] }
  have hm (A B : Matrix (Fin k) (Fin k) R) : ι (A * B) = ι A * ι B := by
    change padMatrix (A * B) = padMatrix A * padMatrix B
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
      simp [padMatrix, hi, hj, Matrix.mul_apply]
  refine ⟨ι, fun _ => rfl, fun A B => by rw [map_sub, hm, hm], ?_⟩
  intro A B h
  change padMatrix A = padMatrix B at h
  ext i j
  simpa [padMatrix] using congrFun (congrFun h i.castSucc) j.castSucc
