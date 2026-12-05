import OMAStatements.S_mo_368982
import Mathlib

/-!
By `MvPolynomial.coeff_pderiv`, the coefficient of `m` in the divergence is exactly the left side
of the coefficient identity at `m`. A polynomial vanishes iff all its coefficients vanish.
-/

open MvPolynomial Finsupp in
theorem OMA.solution : type_of% @OMA.S_mo_368982.main := by
  intro p q r
  have key : ∀ m : Fin 3 →₀ ℕ, coeff m (pderiv 0 p + pderiv 1 q + pderiv 2 r) =
      coeff (m + single 0 1) p * (m 0 + 1) + coeff (m + single 1 1) q * (m 1 + 1) +
        coeff (m + single 2 1) r * (m 2 + 1) := fun m => by
    rw [coeff_add, coeff_add, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  constructor
  · intro h m
    rw [← key, h, coeff_zero]
  · intro h
    ext m
    rw [key, h, coeff_zero]
