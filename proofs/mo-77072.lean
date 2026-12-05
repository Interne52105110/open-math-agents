import OMAStatements.S_mo_77072
import Mathlib

/-!
The closed unit ball `Z` of `ℚ_[p]^n` is compact, so the image of `Z` under a map continuous on `Z`
is compact, hence closed. But `Z \ {0}` is not closed: the points with all coordinates `p ^ k`
lie in it and tend to `0`.
-/

open Filter Topology Metric in
theorem OMA.solution : type_of% @OMA.S_mo_77072.main := by
  intro p _ n hn
  show ¬ ∃ f : (Fin n → ℚ_[p]) → (Fin n → ℚ_[p]), ContinuousOn f (closedBall 0 1) ∧
    f '' (closedBall 0 1) = closedBall 0 1 \ {0}
  rintro ⟨f, hf, hfZ⟩
  have hc : IsClosed (closedBall (0 : Fin n → ℚ_[p]) 1 \ {0}) := by
    rw [← hfZ]
    exact ((isCompact_closedBall 0 1).image_of_continuousOn hf).isClosed
  have hmem : ∀ k : ℕ,
      (fun _ : Fin n => (p : ℚ_[p]) ^ k) ∈ closedBall (0 : Fin n → ℚ_[p]) 1 \ {0} := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
    · intro h
      have h0 := congrFun (Set.mem_singleton_iff.mp h) ⟨0, by omega⟩
      exact pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h0
  have ht : Tendsto (fun k : ℕ => fun _ : Fin n => (p : ℚ_[p]) ^ k) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro _
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  have h0 := hc.mem_of_tendsto ht (Filter.Eventually.of_forall hmem)
  exact h0.2 (Set.mem_singleton _)
