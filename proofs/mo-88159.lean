import OMAStatements.S_mo_88159
import Mathlib

/-!
Prove the chain rule for linear substitution by polynomial induction.
After applying it twice, the inner sum is a dot product of rows.
-/

open OMA.S_mo_88159 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_88159.main := by
  intro k Q P
  let A : MvPolynomial (Fin k) ℝ →ₐ[ℝ] MvPolynomial (Fin k) ℝ := aeval (fun i : Fin k => ∑ j : Fin k, C (Q.val i j) * X j)
  have chain (i : Fin k) (p : MvPolynomial (Fin k) ℝ) :
      pderiv i (A p) = ∑ j, C (Q.val j i) * A (pderiv j p) := by
    have hx (n : Fin k) : pderiv i (A (X n)) = C (Q.val n i) := by
      simp only [A, aeval_X, map_sum, pderiv_C_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [pderiv_X_of_ne hj, mul_zero]
      · simp
    induction p using MvPolynomial.induction_on with
    | C a => simp [A]
    | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
    | mul_X p n hp =>
      simp only [map_mul, pderiv_mul, hx, hp, map_add, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, mul_assoc]
      congr 1
      rw [Finset.sum_eq_single n]
      · simp [mul_comm]
      · intro j _ hj
        rw [pderiv_X_of_ne (Ne.symm hj), map_zero, mul_zero, mul_zero]
      · simp
  have dot (j l : Fin k) : ∑ i, C (σ := Fin k) (Q.val j i) * C (Q.val l i) =
      if j = l then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M j l)
      ((Matrix.mem_orthogonalGroup_iff _ _).mp Q.property)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    simp only [← map_mul, ← map_sum, h, apply_ite C, map_one, map_zero]
  change (∑ i, pderiv i (pderiv i (A P))) = A (∑ j, pderiv j (pderiv j P))
  simp only [chain, map_sum, pderiv_C_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, dot]
