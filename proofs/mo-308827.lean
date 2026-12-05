import OMAStatements.S_mo_308827
import Mathlib

/-!
(1) `n ^ 2 < n ^ 2 + 1 < (n + 1) ^ 2`, so no square lies strictly in between.
(2) `n / (n ^ 2 + 1) ≥ (1 / 2) * (1 / n)`, and the harmonic series diverges.
(3) By (2) the probabilities have infinite sum, so the second Borel-Cantelli lemma applies.
-/

theorem OMA.solution : type_of% @OMA.S_mo_308827.main := by
  have h2 : ¬ Summable (fun n : ℕ => (n : ℝ) / ((n : ℝ)^2 + 1)) := by
    intro hs
    have hle : ∀ n : ℕ, (1/2 : ℝ) * (1 / (n : ℝ)) ≤ (n : ℝ) / ((n : ℝ)^2 + 1) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    have hs' := Summable.of_nonneg_of_le (fun n => by positivity) hle hs
    exact Real.not_summable_one_div_natCast
      ((summable_mul_left_iff (by norm_num : (1/2 : ℝ) ≠ 0)).1 hs')
  refine ⟨?_, h2, ?_⟩
  · rintro n hn ⟨k, hk⟩
    rcases le_or_gt k n with h | h
    · nlinarith [Nat.mul_le_mul h h]
    · have h' : n + 1 ≤ k := h
      nlinarith [Nat.mul_le_mul h' h']
  · intro Ω _ μ _ s hsm hs hμ
    refine ProbabilityTheory.measure_limsup_eq_one hsm hs ?_
    simp only [hμ]
    by_contra hne
    apply h2
    have hsum := (ENNReal.tsum_coe_ne_top_iff_summable_coe
      (f := fun n : ℕ => Real.toNNReal ((n : ℝ) / ((n : ℝ)^2 + 1)))).1 hne
    exact hsum.congr fun n => Real.coe_toNNReal _ (by positivity)
