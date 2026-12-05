import OMAStatements.S_mo_311566
import Mathlib

/-!
These are exactly Newton's identities as stated in Mathlib
(`MvPolynomial.mul_esymm_eq_sum`), for σ = Fin n and R = ℚ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_311566.main := by
  intro n k
  exact MvPolynomial.mul_esymm_eq_sum (Fin n) ℚ k
