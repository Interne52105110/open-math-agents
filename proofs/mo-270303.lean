import OMAStatements.S_mo_270303
import Mathlib

/-!
If ‖u‖ + t‖v‖ ≤ (t-1)K then for k ≥ K the ratio ‖(u+k)/(v+k)‖ is at most t, so
‖R u v k‖ ≤ C u v K * t^k for every k. Hence by the multinomial theorem
‖L m‖ ≤ M t^(2m) (∑ ‖x i‖)^m = M q^m with M = C a 1 K * ∏ C (b i) (c i) K,
which gives summability and the geometric tail bound M q^N / (1 - q).
-/

open OMA.S_mo_270303 in
theorem OMA.solution : type_of% @OMA.S_mo_270303.main := by
  intro d a b c x _ t K N ht q hq hKa hKb
  have hqdef : q = t ^ 2 * ∑ i, ‖x i‖ := rfl
  have hR : ∀ u v : ℂ, ‖u‖ + t * ‖v‖ ≤ (t - 1) * K → ∀ k, ‖R u v k‖ ≤ C u v K * t ^ k := by
    intro u v huv
    have hstep : ∀ j : ℕ, K ≤ j → ‖R u v (j + 1)‖ ≤ t * ‖R u v j‖ := by
      intro j hj
      have hRs : R u v (j + 1) = R u v j * ((u + j) / (v + j)) := rfl
      rw [hRs, norm_mul, norm_div, mul_comm t]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply div_le_of_le_mul₀ (norm_nonneg _) (by linarith)
      have h1 : ‖u + (j : ℂ)‖ ≤ ‖u‖ + j := by
        have := norm_add_le u (j : ℂ)
        rwa [Complex.norm_natCast] at this
      have h2 : (j : ℝ) ≤ ‖v + (j : ℂ)‖ + ‖v‖ := by
        have := norm_add_le (v + (j : ℂ)) (-v)
        have e : v + (j : ℂ) + -v = j := by ring
        rwa [e, norm_neg, Complex.norm_natCast] at this
      have hjK : (K : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [mul_le_mul_of_nonneg_left hjK (by linarith : (0 : ℝ) ≤ t - 1),
        mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ t), norm_nonneg v]
    have hgrow : ∀ j, ‖R u v (K + j)‖ ≤ ‖R u v K‖ * t ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc, pow_succ]
        calc ‖R u v (K + j + 1)‖ ≤ t * ‖R u v (K + j)‖ := hstep _ (Nat.le_add_right _ _)
          _ ≤ t * (‖R u v K‖ * t ^ j) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ = ‖R u v K‖ * (t ^ j * t) := by ring
    have hCnn : ∀ k ≤ K, ‖R u v k‖ ≤ C u v K := by
      intro k hk
      unfold OMA.S_mo_270303.C
      exact Finset.single_le_sum (f := fun k => ‖R u v k‖) (fun i _ => norm_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have hC0 : 0 ≤ C u v K := le_trans (norm_nonneg _) (hCnn 0 (Nat.zero_le _))
    intro k
    rcases le_or_gt k K with hk | hk
    · calc ‖R u v k‖ ≤ C u v K := hCnn k hk
        _ = C u v K * 1 := (mul_one _).symm
        _ ≤ C u v K * t ^ k := mul_le_mul_of_nonneg_left (one_le_pow₀ ht.le) hC0
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk.le
      calc ‖R u v (K + j)‖ ≤ ‖R u v K‖ * t ^ j := hgrow j
        _ ≤ C u v K * t ^ (K + j) :=
          mul_le_mul (hCnn K le_rfl) (pow_le_pow_right₀ ht.le (by omega)) (by positivity) hC0
  have hS : 0 ≤ ∑ i, ‖x i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  have hRa := hR a 1 (by rw [norm_one, mul_one]; exact hKa)
  have hRb : ∀ i k, ‖R (b i) (c i) k‖ ≤ C (b i) (c i) K * t ^ k := fun i => hR _ _ (hKb i)
  have hCa0 : 0 ≤ C a 1 K := by
    have := hRa 0
    rw [pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hL : ∀ m, ‖L a b c x m‖ ≤ (C a 1 K * ∏ i, C (b i) (c i) K) * q ^ m := by
    intro m
    unfold OMA.S_mo_270303.L
    calc _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
          ‖(Nat.multinomial Finset.univ k : ℂ) * R a 1 m *
            ∏ i, (R (b i) (c i) (k i) * x i ^ k i)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
          (Nat.multinomial Finset.univ k : ℝ) * (C a 1 K * t ^ m) *
            ∏ i, (C (b i) (c i) K * t ^ (k i) * ‖x i‖ ^ (k i)) := by
          apply Finset.sum_le_sum
          intro k _
          rw [norm_mul, norm_mul, norm_prod, Complex.norm_natCast]
          apply mul_le_mul (mul_le_mul_of_nonneg_left (hRa m) (Nat.cast_nonneg _))
          · apply Finset.prod_le_prod (fun i _ => by positivity)
            intro i _
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_right (hRb i (k i)) (by positivity)
          · exact Finset.prod_nonneg (fun i _ => by positivity)
          · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCa0 (by positivity))
      _ = ∑ k ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
          (C a 1 K * ∏ i, C (b i) (c i) K) * t ^ m * t ^ m *
            ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, ‖x i‖ ^ (k i)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            (Finset.mem_piAntidiag.mp hk).1]
          ring
      _ = (C a 1 K * ∏ i, C (b i) (c i) K) * t ^ m * t ^ m * (∑ i, ‖x i‖) ^ m := by
          rw [← Finset.mul_sum, Finset.sum_pow_eq_sum_piAntidiag]
      _ = _ := by rw [hqdef]; ring
  have hsumm : Summable (L a b c x) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq).mul_left _) hL
  refine ⟨hsumm, ?_⟩
  rw [← hsumm.sum_add_tsum_nat_add N, add_sub_cancel_left, div_eq_mul_inv]
  apply tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq0 hq).mul_left
    ((C a 1 K * ∏ i, C (b i) (c i) K) * q ^ N))
  intro i
  refine (hL (i + N)).trans_eq ?_
  rw [pow_add]
  ring
