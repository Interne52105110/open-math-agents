import OMAStatements.S_mo_16303
import Mathlib

/-!
Completing the square termwise: k^2 + (k + a)^2 = 2 (k + a/2)^2 + a^2/2. Summing and dividing by
2T gives the exponent identity, and exp turns the sum of exponents into a product.
-/

theorem OMA.solution : type_of% @OMA.S_mo_16303.main := by
  intro n k a T hT
  rw [← Real.exp_add]
  congr 1
  have hS : ∑ i, ((k i) ^ 2 + (k i + a i) ^ 2) =
      2 * ∑ i, (k i + a i / 2) ^ 2 + (∑ i, (a i) ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hS]
  have h2T : (2 * T) ≠ 0 := mul_ne_zero two_ne_zero hT
  have h4T : (4 * T) ≠ 0 := mul_ne_zero four_ne_zero hT
  rw [div_add_div _ _ h4T hT, div_eq_div_iff h2T (mul_ne_zero h4T hT)]
  ring
