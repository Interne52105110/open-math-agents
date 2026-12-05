import OMAStatements.S_mo_173195
import Mathlib

/-!
At q = 1 every power of q is 1 and the product is 2^n, so the n-th term is (2u)^n.
The geometric series with ratio 2u, of norm below 1, sums to (1 - 2u)⁻¹.
-/

theorem OMA.solution : type_of% @OMA.S_mo_173195.main := by
  intro u hu
  have h : (fun n : ℕ => (1:ℝ)^(n*(n+1)/2) *
      (∏ i ∈ Finset.range n, (1+(1:ℝ)^(i+1))) * u^n) = fun n : ℕ => (2*u)^n := by
    funext n
    simp only [one_pow, one_mul, Finset.prod_const, Finset.card_range, one_add_one_eq_two, mul_pow]
  rw [h]
  exact hasSum_geometric_of_norm_lt_one hu
