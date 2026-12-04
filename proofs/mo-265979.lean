import OMAStatements.S_mo_265979
import Mathlib

/-!
Induction on the length. Length zero: both sides are the Kronecker delta (sum over `PUnit`).
Length n+1: `A ^ (n+1) = A ^ n * A`, expand the matrix product, rewrite with the induction
hypothesis, and split the sum over `Prefixes V n × V` into a double sum, then swap the sums.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265979.main := by
  intro V R _ _ _ A n
  induction n with
  | zero =>
    intro i j
    change (A ^ 0) i j = ∑ _p : PUnit, (if i = j then (1 : R) else 0)
    rw [pow_zero, Matrix.one_apply]
    simp
  | succ n ih =>
    intro i j
    change (A ^ (n + 1)) i j = ∑ p : OMA.S_mo_265979.Prefixes V n × V,
      OMA.S_mo_265979.walkWeight A n i p.2 p.1 * A p.2 j
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [ih, Finset.sum_mul]
