import OMAStatements.S_mo_151399
import Mathlib

/-!
Expand the product: `∏ e ∈ s, (x^e + 1) = ∑ H ∈ s.powerset, ∏ e ∈ H, x^e`, and the inner product
is the monomial with exponent `∑ e ∈ H, incidence e`. So the coefficient counts the sub-families `H`
whose total incidence vector is constantly `r`; evaluated at a vertex `v`, that total is the number
of edges of `H` containing `v`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_151399.main := by
  intro n r
  have key : ∀ H : Finset (Finset (Fin n)),
      (∀ v : Fin n, (H.filter fun e => v ∈ e).card = r) ↔
        (∑ e ∈ H, OMA.S_mo_151399.incidence e) =
          Finsupp.equivFunOnFinite.symm (fun _ : Fin n => r) := by
    intro H
    rw [Finsupp.ext_iff]
    refine forall_congr' fun v => ?_
    rw [Finsupp.finsetSum_apply, Finsupp.coe_equivFunOnFinite_symm, Finset.card_filter]
    simp only [OMA.S_mo_151399.incidence, Finsupp.coe_equivFunOnFinite_symm]
  rw [Finset.prod_add_one, MvPolynomial.coeff_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
  exact if_congr (key H) rfl rfl
