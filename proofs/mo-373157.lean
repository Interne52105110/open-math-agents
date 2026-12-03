import OMAStatements.S_mo_373157
import Mathlib

/-!
Expand the triple product into a triple sum of singles `single (r * q * r') (sign q)`, take the
coefficient at `g`, swap the sums so that `q` is outermost, collapse the innermost sum using
`r * q * r' = g ↔ r' = (r * q)⁻¹ * g`, and count the remaining terms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_373157.main := by
  intro n R C g
  classical
  unfold OMA.S_mo_373157.rowSum OMA.S_mo_373157.columnSum OMA.S_mo_373157.signedCount
    OMA.S_mo_373157.rowCount
  simp only [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul, mul_one,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [← eq_inv_mul_iff_mul_eq]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, mul_comm]
