import OMAStatements.S_mo_487134
import Mathlib

/-!
Left translation permutes the terms of the orbit sum. Apply the sign
formula for products of antisymmetric factors to the differences.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487134.main := by
  intro n
  constructor
  · intro p τ
    simp only [map_sum, MvPolynomial.rename_rename]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => MvPolynomial.rename σ p)
  · intro σ Δ
    simp only [Δ, map_prod, map_sub, MvPolynomial.rename_X]
    exact σ.prod_Ioi_comp_eq_sign_mul_prod
      (f := fun i j => (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) ℤ))
      (fun i j => (neg_sub _ _).symm)
