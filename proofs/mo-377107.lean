import OMAStatements.S_mo_377107
import Mathlib

/-!
Cyclotomic irreducibility over the rationals gives the power character isomorphism.
Cyclotomic extensions are abelian Galois.
-/

theorem OMA.solution : type_of% @OMA.S_mo_377107.main := by
  intro n _ K _ _ _
  exact ⟨⟨IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))⟩,
    IsCyclotomicExtension.isAbelianGalois {n} ℚ K⟩
