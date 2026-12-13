import OMAStatements.S_mo_187527
import Mathlib

/-!
The partial sums telescope. Once the scale exceeds the norm, the cutoff is one
and all subsequent terms vanish, so a finite sum gives the full series.
-/

open OMA.S_mo_187527 in
theorem OMA.solution : type_of% @OMA.S_mo_187527.main := by
  intro E _ _ φ h₁ h₀
  have hn (j : ℕ) (x : E) :
      ‖((2 : ℝ) ^ (-(j : ℤ))) • x‖ = ‖x‖ / 2 ^ j := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast,
      div_eq_inv_mul]
  have hs (j : ℕ) (x : E) (h : ‖x‖ ≤ (2 : ℝ) ^ j ∨ (2 : ℝ) ^ (j + 2) ≤ ‖x‖) :
      dyadicPiece φ (j + 1) x = 0 := by
    rw [dyadicPiece, ← Nat.cast_succ, sub_eq_zero]
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    rcases h with h | h
    · refine (h₁ _ ?_).trans (h₁ _ ?_).symm <;> rw [hn, div_le_iff₀ (by positivity), one_mul]
      · rw [pow_succ]
        linarith
      · exact h
    · rw [pow_succ, pow_succ] at h
      refine (h₀ _ ?_).trans (h₀ _ ?_).symm <;> rw [hn, le_div_iff₀ (by positivity)]
      · rw [pow_succ]
        linarith
      · linarith
  have ht (N : ℕ) (x : E) : ∑ k ∈ Finset.range (N + 1), dyadicPiece φ k x =
      φ (((2 : ℝ) ^ (-(N : ℤ))) • x) := by
    induction N with
    | zero => simp [dyadicPiece]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, dyadicPiece, Nat.cast_succ]
      abel
  refine ⟨hs, ht, ?_⟩
  intro x
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 2)
  have he : HasSum (fun k => dyadicPiece φ k x) 1 := by
    have hu : ∑ k ∈ Finset.range (N + 1), dyadicPiece φ k x = 1 := by
      rw [ht]
      apply h₁
      rw [hn, div_le_iff₀ (by positivity), one_mul]
      exact hN.le
    rw [← hu]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    cases k with
    | zero => omega
    | succ j =>
      exact hs j x (Or.inl (hN.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))))
  exact ⟨he, he.tsum_eq⟩
