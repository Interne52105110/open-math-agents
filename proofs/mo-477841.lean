import OMAStatements.S_mo_477841
import Mathlib

/-!
The half-integer denominator gives the cosine series. The extra finite product tends to one and is bounded by a factorial, so the exponential series dominates.
-/

open OMA.S_mo_477841 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_477841.main := by
  intro w
  have den (n : ℕ) : pochhammer (1/2) n * (n.factorial : ℂ) * 4 ^ n =
      ((2*n).factorial : ℂ) := by
    induction n with
    | zero => simp [pochhammer]
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.factorial_succ (2*n+1),
        Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ]
      unfold pochhammer at *
      rw [Finset.prod_range_succ]
      push_cast
      rw [← ih]
      ring
  let t (n : ℕ) := (-1 : ℂ)^n * w^(2*n) / ((2*n).factorial : ℂ)
  have term (n : ℕ) : (-w ^ 2 / 4)^n / (pochhammer (1/2) n * (n.factorial : ℂ)) = t n := by
    unfold t
    rw [← den, div_pow, ← neg_one_mul (w ^ 2), mul_pow, pow_mul]
    ring
  have cos : Complex.cos w = ∑' n, t n := Complex.cos_eq_tsum w
  constructor
  · rw [cos]
    exact tsum_congr term
  let P (a : ℂ) (n : ℕ) := ∏ j ∈ Finset.range n, (1 + (j : ℂ) * a⁻¹)
  have inv : Tendsto (fun a : ℂ => a⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have large : ∀ᶠ a : ℂ in cocompact ℂ, 1 ≤ ‖a‖ := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)
  rw [cos]
  have lim : Tendsto (fun a => ∑' n, P a n * t n) (cocompact ℂ) (𝓝 (∑' n, t n)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun a n => P a n * t n)
      (Real.summable_pow_div_factorial (‖w‖ ^ 2)) ?_ ?_
    · intro n
      have hp : Tendsto (fun a => P a n) (cocompact ℂ) (𝓝 1) := by
        have h := tendsto_finsetProd (f := fun (j : ℕ) (a : ℂ) => 1 + (j : ℂ) * a⁻¹)
          (a := fun _ => (1 : ℂ)) (Finset.range n)
          (fun j _ => by simpa using (inv.const_mul (j : ℂ)).const_add 1)
        simpa [P] using h
      simpa using hp.mul_const (t n)
    · filter_upwards [large] with a ha n
      have bound (k : ℕ) : ‖P a k‖ ≤ (k.factorial : ℝ) := by
        induction k with
        | zero => simp [P]
        | succ k ih =>
          unfold P at *
          rw [Finset.prod_range_succ, norm_mul, Nat.factorial_succ, Nat.cast_mul, mul_comm
            ((↑(k+1 : ℕ)) : ℝ)]
          refine mul_le_mul ih ?_ (norm_nonneg _) (by positivity)
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, Complex.norm_natCast, norm_inv, Nat.cast_add, Nat.cast_one,
            add_comm (k : ℝ)]
          exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ ha))
      have fac : (n.factorial : ℝ) * n.factorial ≤ ((2*n).factorial : ℝ) := by
        rw [two_mul]
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n n)
      simp only [t, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, pow_mul]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = (‖P a n‖ * n.factorial) * (‖w‖ ^ 2) ^ n := by ring
        _ ≤ _ := by
          rw [mul_comm ((‖w‖ ^ 2) ^ n)]
          exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
            (bound n) (by positivity)).trans fac) (by positivity)
  apply lim.congr'
  filter_upwards [large] with a ha
  have ha0 : a ≠ 0 := by intro e; simp [e] at ha; norm_num at ha
  unfold hyp1F1
  apply tsum_congr
  intro n
  have ep : P a n = pochhammer a n / a^n := by
    unfold P pochhammer
    have h (j : ℕ) : 1 + (j : ℂ) * a⁻¹ = (a + j) / a := by
      rw [add_div, div_self ha0, div_eq_mul_inv]
    simp_rw [h]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  rw [ep, ← term, div_pow, div_pow, mul_pow]
  ring
