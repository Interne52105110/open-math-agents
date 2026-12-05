import OMAStatements.S_mo_251068
import Mathlib

/-!
Expand the product of sums into a sum over all choices `m : Fin (d+1) → Fin (n+1)`; each term is a
product of monomials, hence the monomial with exponent the sum of exponents and coefficient the
product of weights. Taking the coefficient of `degree n d` keeps exactly the `m` whose exponent sum
is `degree n d`, which (evaluating the two coordinates) means `∑ m j = n` and `∑ j * m j = d`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_251068.main := by
  intro n d
  have key : ∀ m : Fin (d + 1) → Fin (n + 1),
      (∑ i : Fin (d + 1), OMA.S_mo_251068.degree (m i) ((i : ℕ) * (m i : ℕ)) =
          OMA.S_mo_251068.degree n d) ↔
        ((∑ j : Fin (d + 1), (m j : ℕ)) = n ∧
          (∑ j : Fin (d + 1), (j : ℕ) * (m j : ℕ)) = d) := by
    intro m
    rw [Finsupp.ext_iff, Fin.forall_fin_two]
    simp [OMA.S_mo_251068.degree, Finsupp.finsetSum_apply]
  simp only [OMA.S_mo_251068.factor]
  rw [Fintype.prod_sum]
  simp only [← MvPolynomial.monomial_sum_prod]
  rw [MvPolynomial.coeff_sum, Finset.sum_filter]
  simp only [MvPolynomial.coeff_monomial, key]
