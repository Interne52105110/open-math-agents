import OMAStatements.S_oeis_a181776
import Mathlib

/-!
The statement is false as formalised. Carmichael's function satisfies λ(k) ≤ φ(k) ≤ k, so
λ(λ(n)) ≤ n. A set of density one is unbounded, and ε tends to 0, so we may pick n in the set
with n ≥ 27 and 1 + ε n > 0. Then log log log n > 0, the exponent is positive, and the right
side is strictly larger than n, a contradiction.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181776.main) := by
  rintro ⟨s, ε, hd, hε, h⟩
  have hc : ∀ k, OMA.S_oeis_a181776.carmichael k ≤ k := by
    intro k
    unfold OMA.S_oeis_a181776.carmichael
    split_ifs with hk
    · omega
    · rw [← ArithmeticFunction.carmichael_eq_exponent hk]
      exact (Nat.le_of_dvd (Nat.totient_pos.2 (Nat.pos_of_ne_zero hk))
        (ArithmeticFunction.carmichael_dvd_totient k)).trans (Nat.totient_le k)
  obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.1
    (hε.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)))
  have hs : ∃ n ∈ s, M1 + 27 ≤ n := by
    by_contra hne
    simp only [not_exists, not_and, not_le] at hne
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1
      (hd.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)))
    have h1 := hN0 (N0 + 2 * (M1 + 27) + 1) (by omega)
    have h2 : OMA.S_oeis_a181776.countBelow s (N0 + 2 * (M1 + 27) + 1) ≤ M1 + 27 := by
      unfold OMA.S_oeis_a181776.countBelow
      calc _ ≤ (Finset.range (M1 + 27)).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
            exact hne x hx.2
        _ = M1 + 27 := Finset.card_range _
    have hN : (0:ℝ) < ((N0 + 2 * (M1 + 27) + 1 : ℕ) : ℝ) := by positivity
    rw [lt_div_iff₀ hN] at h1
    have h3 : ((OMA.S_oeis_a181776.countBelow s (N0 + 2 * (M1 + 27) + 1) : ℕ) : ℝ)
        ≤ ((M1 + 27 : ℕ) : ℝ) := by exact_mod_cast h2
    have h4 : (0:ℝ) ≤ N0 := Nat.cast_nonneg _
    push_cast at h1 h3
    linarith
  obtain ⟨n, hns, hn⟩ := hs
  have he := hM1 n (by omega)
  have hn27 : (27:ℝ) ≤ n := by exact_mod_cast (show 27 ≤ n by omega)
  have hnpos : (0:ℝ) < n := by linarith
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h3 : Real.exp (Real.exp 1) < n := by
    calc Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.2 he1
      _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 3 := by gcongr
      _ = 27 := by norm_num
      _ ≤ n := hn27
  have hl1 : Real.exp 1 < Real.log n := (Real.lt_log_iff_exp_lt hnpos).2 h3
  have hlpos : 0 < Real.log n := by have := Real.exp_pos 1; linarith
  have hl2 : 1 < Real.log (Real.log n) := (Real.lt_log_iff_exp_lt hlpos).2 hl1
  have hl3 : 0 < Real.log (Real.log (Real.log n)) := Real.log_pos hl2
  have hpos : 0 < (1 + ε n) * Real.log (Real.log n) ^ 2 * Real.log (Real.log (Real.log n)) := by
    have h0 : 0 < 1 + ε n := by linarith
    exact mul_pos (mul_pos h0 (pow_pos (by linarith) 2)) hl3
  have hexp := Real.one_lt_exp_iff.2 hpos
  have key := h n hns
  have hcc : (OMA.S_oeis_a181776.carmichael (OMA.S_oeis_a181776.carmichael n) : ℝ) ≤ n := by
    exact_mod_cast (hc _).trans (hc n)
  rw [key] at hcc
  have := mul_lt_mul_of_pos_left hexp hnpos
  linarith
