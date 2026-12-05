import OMAStatements.S_mo_20326
import Mathlib

/-!
The key bound: for r = |q| at most 1, |term q (m+2) (n+1)| = r ^ ((m+2) ^ (n+1)) is at most
r ^ (m+2) * r ^ n, since (m+2) ^ (n+1) is at least m+2+n. This gives absolute summability for
|q| < 1 (so the iterated sums may be swapped), and for |q| at most 1/2 the bound
|abelValue q| at most |q|/2 + 4 |q|^2, which tends to 0. The boundary series equals q / (1 + r)
for 0 < r < 1, which tends to q / 2. At q = 0 every term vanishes.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_20326.main := by
  have hexp : ∀ m n : ℕ, m + 2 + n ≤ (m + 2) ^ (n + 1) := by
    intro m n
    have h1 : n < (m + 2) ^ n :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) n)
    have h2 := Nat.mul_le_mul (Nat.succ_le_of_lt h1) (le_refl (m + 2))
    rw [pow_succ]
    nlinarith
  have hb : ∀ q : ℂ, ‖q‖ ≤ 1 → ∀ m n : ℕ,
      ‖OMA.S_mo_20326.term q (m + 2) (n + 1)‖ ≤ ‖q‖ ^ (m + 2) * ‖q‖ ^ n := by
    intro q hq m n
    unfold OMA.S_mo_20326.term
    rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← pow_add]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq (hexp m n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    have hsum : Summable (fun p : ℕ × ℕ => ‖q‖ ^ (p.1 + 2) * ‖q‖ ^ p.2) :=
      Summable.mul_of_nonneg (f := fun m : ℕ => ‖q‖ ^ (m + 2)) (g := fun n : ℕ => ‖q‖ ^ n)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ ^ 2) |>.congr
          (fun m => by ring))
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
        (fun m => pow_nonneg (norm_nonneg q) _) (fun n => pow_nonneg (norm_nonneg q) _)
    have hS : Summable (fun p : ℕ × ℕ => ‖OMA.S_mo_20326.term q (p.1 + 2) (p.2 + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hb q hq.le p.1 p.2) hsum
    refine ⟨hS, ?_⟩
    exact (Summable.tsum_comm (f := fun b c => OMA.S_mo_20326.term q (b + 2) (c + 1))
      hS.of_norm).symm
  · intro q
    have hne : (1 + ((1 : ℝ) : ℂ)) ≠ 0 := by norm_num
    have hc : ContinuousAt (fun r : ℝ => q * (1 + (r : ℂ))⁻¹) 1 :=
      continuousAt_const.mul
        ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).inv₀ hne)
    have hv : q * (1 + ((1 : ℝ) : ℂ))⁻¹ = q / 2 := by norm_num [div_eq_mul_inv]
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    rw [hv] at ht
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hn : ‖(-(r : ℂ))‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have he : (fun n : ℕ => (-1 : ℂ) ^ n * q * (r : ℂ) ^ n) = fun n => q * (-(r : ℂ)) ^ n := by
      funext n
      rw [neg_pow]
      ring
    rw [he, tsum_mul_left, tsum_geometric_of_norm_lt_one hn, sub_neg_eq_add]
  · have h0 : ∀ m n : ℕ, OMA.S_mo_20326.term 0 (m + 2) (n + 1) = 0 := by
      intro m n
      unfold OMA.S_mo_20326.term
      rw [zero_pow (pow_ne_zero _ (by omega)), mul_zero]
    simp only [OMA.S_mo_20326.abelValue, h0, tsum_zero, zero_div, add_zero]
  · have hbound : ∀ q : ℂ, ‖q‖ ≤ 1 / 2 →
        ‖OMA.S_mo_20326.abelValue q‖ ≤ ‖q‖ / 2 + 4 * ‖q‖ ^ 2 := by
      intro q hq
      have hr0 := norm_nonneg q
      have hr1 : ‖q‖ < 1 := by linarith
      have hinv : (1 - ‖q‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      have hinv0 : 0 ≤ (1 - ‖q‖)⁻¹ := inv_nonneg.mpr (by linarith)
      have hin : ∀ m : ℕ, ‖∑' n : ℕ, OMA.S_mo_20326.term q (m + 2) (n + 1)‖ ≤
          ‖q‖ ^ 2 * (1 - ‖q‖)⁻¹ * ‖q‖ ^ m := by
        intro m
        have h := tsum_of_norm_bounded
          ((hasSum_geometric_of_lt_one hr0 hr1).mul_left (‖q‖ ^ (m + 2)))
          (fun n => hb q hr1.le m n)
        calc _ ≤ ‖q‖ ^ (m + 2) * (1 - ‖q‖)⁻¹ := h
          _ = _ := by ring
      have hout := tsum_of_norm_bounded
        ((hasSum_geometric_of_lt_one hr0 hr1).mul_left (‖q‖ ^ 2 * (1 - ‖q‖)⁻¹)) hin
      unfold OMA.S_mo_20326.abelValue
      have hq2 : ‖q / 2‖ = ‖q‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
      have hfin : ‖q‖ ^ 2 * (1 - ‖q‖)⁻¹ * (1 - ‖q‖)⁻¹ ≤ 4 * ‖q‖ ^ 2 := by
        have h4 : (1 - ‖q‖)⁻¹ * (1 - ‖q‖)⁻¹ ≤ 2 * 2 := mul_le_mul hinv hinv hinv0 (by norm_num)
        nlinarith [sq_nonneg ‖q‖]
      calc _ ≤ ‖q / 2‖ + ‖∑' m : ℕ, ∑' n : ℕ, OMA.S_mo_20326.term q (m + 2) (n + 1)‖ :=
            norm_add_le _ _
        _ ≤ ‖q‖ / 2 + 4 * ‖q‖ ^ 2 := by rw [hq2]; linarith
    have hcont : Continuous fun q : ℂ => ‖q‖ / 2 + 4 * ‖q‖ ^ 2 := by fun_prop
    have hlim : Tendsto (fun q : ℂ => ‖q‖ / 2 + 4 * ‖q‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto 0
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)]
      with q hq
    rw [mem_closedBall_zero_iff] at hq
    exact hbound q hq
