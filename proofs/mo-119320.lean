import OMAStatements.S_mo_119320
import Mathlib

/-!
Represent i by the diagonal matrix with entries 1 and -1 and j by
the matrix exchanging the coordinates. Half-sums and half-differences
recover all four coefficients.
-/

theorem OMA.solution : type_of% @OMA.S_mo_119320.main := by
  refine ⟨{
    toFun := fun q => !![q.re + q.imI, q.imJ + q.imK; q.imJ - q.imK, q.re - q.imI]
    invFun := fun A => ⟨(A 0 0 + A 1 1) / 2, (A 0 0 - A 1 1) / 2,
      (A 0 1 + A 1 0) / 2, (A 0 1 - A 1 0) / 2⟩
    left_inv := by
      intro q
      apply QuaternionAlgebra.ext <;> simp
    right_inv := by
      intro A
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    map_mul' := by
      intro x y
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    map_add' := by
      intro x y
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    commutes' := by
      intro r
      rw [QuaternionAlgebra.algebraMap_eq, Algebra.algebraMap_eq_smul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  }⟩
