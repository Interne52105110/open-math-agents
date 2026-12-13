import OMAStatements.S_mo_112419
import Mathlib

/-!
Expand the denominator as a geometric series. Absolute convergence
allows grouping pairs of positive integers by product, where the
divisor sum of the totient gives the product itself.
-/

open OMA.S_mo_112419 in
theorem OMA.solution : type_of% @OMA.S_mo_112419.main := by
  have mainSum (x : ℝ) (hx : |x| < 1) :
      ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) =
        x / (1 - x) ^ 2 := by
    have hr : ‖x‖ < 1 := hx
    let F (p : ℕ+ × ℕ+) := (Nat.totient p.1 : ℝ) * x ^ (p.1.val * p.2.val)
    have hs : Summable F := by
      refine Summable.of_norm_bounded (summable_prod_mul_pow 1
        (show ‖‖x‖‖ < 1 by simpa using hr)).prod_symm ?_
      intro p
      change ‖F p‖ ≤ (p.1.val : ℝ) ^ 1 * ‖x‖ ^ (p.2.val * p.1.val)
      simp only [F, norm_mul, norm_pow, Real.norm_natCast, pow_one, mul_comm p.2.val p.1.val]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _)) (by positivity)
    have hσ : Summable (fun p => F (sigmaAntidiagonalEquivProd p)) := sigmaAntidiagonalEquivProd.summable_iff.mpr hs
    calc
      _ = ∑' p, F p := by
        rw [hs.tsum_prod]
        refine tsum_congr fun n => ?_
        have hpow : ‖x ^ n.val‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg _) hr n.ne_zero
        rw [div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one hpow, ← tsum_mul_left,
          tsum_pnat_eq_tsum_succ (f := fun m => (Nat.totient n : ℝ) * x ^ (n.val * m))]
        exact tsum_congr fun m => by rw [pow_mul, pow_succ', mul_assoc]
      _ = ∑' n : ℕ+, (n.val : ℝ) * x ^ n.val := by
        rw [← sigmaAntidiagonalEquivProd.tsum_eq F, hσ.tsum_sigma]
        refine tsum_congr fun n => ?_
        rw [tsum_fintype, Finset.univ_eq_attach]
        change (∑ p ∈ n.val.divisorsAntidiagonal.attach,
          (Nat.totient p.val.1 : ℝ) * x ^ (p.val.1 * p.val.2)) = _
        rw [Finset.sum_attach _ (fun p : ℕ × ℕ => (Nat.totient p.1 : ℝ) * x ^ (p.1 * p.2)),
          Nat.sum_divisorsAntidiagonal (fun a b => (Nat.totient a : ℝ) * x ^ (a * b))]
        calc
          _ = ∑ d ∈ n.val.divisors, (Nat.totient d : ℝ) * x ^ n.val :=
            Finset.sum_congr rfl fun d hd => by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
          _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_totient]
      _ = _ := by
        have h := hasSum_coe_mul_geometric_of_norm_lt_one hr
        rw [← h.tsum_eq, ← tsum_zero_pnat_eq_tsum_nat h.summable]
        simp
  refine ⟨mainSum, ?_⟩
  have h := mainSum (1 / 2) (by norm_num)
  norm_num only [show (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 by norm_num] at h
  refine Eq.trans (tsum_congr fun n => ?_) h
  have hn : 1 < (2 : ℝ) ^ n.val := one_lt_pow₀ (by norm_num) n.ne_zero
  rw [div_pow, one_pow, div_eq_div_iff (by linarith)
    (sub_ne_zero.mpr (ne_of_gt ((div_lt_iff₀ (by positivity)).mpr (by simpa using hn))))]
  linear_combination -(Nat.totient n : ℝ) *
    (div_mul_cancel₀ (1 : ℝ) (by positivity : (2 : ℝ) ^ n.val ≠ 0))
