import OMAStatements.S_mo_332864
import Mathlib

/-!
Faulhaber's formula `(p + 1) * ∑_{k < n} k^p = B_{p+1}(n) - B_{p+1}` shows that `q` agrees with
`r = (B_{p+1}(X) - B_{p+1}) / (p + 1) - 0^p` at every integer `n ≥ 1`, hence `q = r`.
Since `∫₀¹ B_{p+1} = 0`, the integral is `-B_{p+1} / (p + 1) - 0^p`, which equals
`-B⁺_{p+1} / (p + 1)` in both cases `p = 0` and `p ≥ 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332864.main := by
  intro p q hq
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : Polynomial ℝ, r = Polynomial.C (1 / ((p : ℝ) + 1)) *
      ((Polynomial.bernoulli (p + 1)).map (algebraMap ℚ ℝ) -
        Polynomial.C (bernoulli (p + 1) : ℝ)) - Polynomial.C ((0 : ℝ) ^ p) := ⟨_, rfl⟩
  have key : ∀ n : ℕ, ((p : ℝ) + 1) * ∑ k ∈ Finset.range n, (k : ℝ) ^ p =
      ((Polynomial.bernoulli (p + 1)).map (algebraMap ℚ ℝ)).eval (n : ℝ) -
        (bernoulli (p + 1) : ℝ) := by
    intro n
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Polynomial.sum_range_pow_eq_bernoulli_sub n p)
    push_cast [Nat.succ_eq_add_one] at h
    rw [Polynomial.eval_natCast_map, eq_ratCast]
    linarith
  have hsum : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ p =
      ∑ k ∈ Finset.range n, (k : ℝ) ^ p - (0 : ℝ) ^ p := by
    intro n hn
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
    simp
  have hqr : q = r := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) := fun a c h => by
      simpa using h
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rw [hq _ (by omega), hsum _ (by omega), hr]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [← key (n + 1), one_div, inv_mul_cancel_left₀ hp1]
  have hev : ∀ x : ℝ, r.eval x = 1 / ((p : ℝ) + 1) * bernoulliFun (p + 1) x -
      (1 / ((p : ℝ) + 1) * (bernoulli (p + 1) : ℝ) + (0 : ℝ) ^ p) := by
    intro x
    simp only [hr, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, bernoulliFun]
    ring
  rw [hqr]
  simp only [hev]
  rw [intervalIntegral.integral_sub ((intervalIntegrable_bernoulliFun (p + 1) 0 1).const_mul _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    integral_bernoulliFun_eq_zero (by omega), intervalIntegral.integral_const]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · norm_num [bernoulli_one, bernoulli'_one]
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), zero_pow (by omega)]
    rw [smul_eq_mul]
    ring
