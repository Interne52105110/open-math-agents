import OMAStatements.S_mo_209079
import Mathlib

/-!
This is Hilbert's Nullstellensatz as stated in Mathlib, with both fields equal to K and σ = Fin n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_209079.main := by
  intro K _ _ n I
  exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I
