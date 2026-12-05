import OMAStatements.S_mo_348254
import Mathlib

/-!
This is the Mathlib lemma `Matrix.IsHermitian.det_eq_prod_eigenvalues`: the determinant of a
Hermitian matrix is the product of its eigenvalues (spectral theorem).
-/

theorem OMA.solution : type_of% @OMA.S_mo_348254.main := by
  intro n A hA
  exact hA.det_eq_prod_eigenvalues
