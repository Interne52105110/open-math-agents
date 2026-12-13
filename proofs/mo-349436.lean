import OMAStatements.S_mo_349436
import Mathlib

/-!
Conjugating diagonal matrices reduces both inversion and differentiation
to scalar powers. The second limit factors into two first differences.
-/

open OMA.S_mo_349436 in
theorem OMA.solution : type_of% @OMA.S_mo_349436.main := by
  refine ⟨?_, by norm_num⟩
  intro n P Q s c hPQ hQP hs
  have inv (q : ℝ) (hq : q ≠ 0) : Rmat P Q s c q * Smat P Q s c q = 1 := by
    have d : (fun i => s i * q ^ c i * (s i * q ^ (-c i))) = fun _ => (1 : ℝ) := by
      funext i
      rw [mul_mul_mul_comm, ← zpow_add₀ hq, add_neg_cancel, zpow_zero, mul_one]
      rcases hs i with h | h <;> norm_num [h]
    unfold Rmat Smat
    rw [← mul_assoc, ← mul_assoc, mul_assoc (P * _) Q P, hQP, mul_one,
      mul_assoc P, Matrix.diagonal_mul_diagonal, d, Matrix.diagonal_one, mul_one, hPQ]
  have eq : Rmat P Q s c 1 = Smat P Q s c 1 := by simp [Rmat, Smat]
  have lim (i j : Fin n) : Filter.Tendsto
      (fun t : ℝ => (Rmat P Q s c (1+t) - Smat P Q s c (1+t)) i j / t)
      (nhdsWithin 0 {0}ᶜ) (nhds (Amat P Q s c i j)) := by
    have hd : HasDerivAt (fun q => (Rmat P Q s c q - Smat P Q s c q) i j)
        (Amat P Q s c i j) 1 := by
      have entry (d : Fin n → ℝ) : (P * Matrix.diagonal d * Q) i j =
          ∑ k, P i k * d k * Q k j := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_diagonal]
      simp only [Rmat, Smat, Amat, Matrix.sub_apply, entry, ← Finset.sum_sub_distrib]
      apply HasDerivAt.fun_sum
      intro k _
      have h (m : ℤ) := (((hasDerivAt_zpow m (1 : ℝ) (Or.inl one_ne_zero)).const_mul
        (s k)).const_mul (P i k)).mul_const (Q k j)
      convert! (h (c k)).sub (h (-c k)) using 1
      simp only [one_zpow, Int.cast_neg]
      ring
    simpa only [eq, sub_self, Matrix.zero_apply, sub_zero, smul_eq_mul, div_eq_inv_mul]
      using hd.tendsto_slope_zero
  refine ⟨inv, by simpa only [eq] using inv 1 one_ne_zero, lim, ?_⟩
  intro p q
  apply (lim p.1 q.1 |>.mul (lim p.2 q.2)).congr'
  exact Filter.Eventually.of_forall fun t => by
    simp only [Matrix.sub_apply, Matrix.add_apply, kronecker]
    ring
