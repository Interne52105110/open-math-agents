import OMAStatements.S_mo_36816
import Mathlib

/-!
Apply the fundamental theorem of symmetric polynomials over the rationals.
-/

theorem OMA.solution : type_of% @OMA.S_mo_36816.main := by
  exact MvPolynomial.esymmAlgHom_fin_bijective ℚ
