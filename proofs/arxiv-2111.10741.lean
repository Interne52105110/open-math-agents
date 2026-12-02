import OMAStatements.S_arxiv_2111_10741
import Mathlib

/-!
The balls `closedBall 0 (q ^ k)` with `q = ‖π‖ ∈ (0,1)` are neighbourhoods of zero whose radii
tend to zero as `k → ∞` and to infinity as `k → -∞`. Closed balls of non-zero radius are open in an
ultrametric space, and compact since a locally compact normed field is proper.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10741.main := by
  intro K _ _ _ π hπ hsmall
  have hq0 : 0 < ‖π‖ := norm_pos_iff.mpr hπ
  have hP : ProperSpace K := .of_locallyCompactSpace K
  have hmem : ∀ (k : ℤ) (x : K), x ∈ OMA.S_arxiv_2111_10741.fractionalBall π k ↔ ‖x‖ ≤ ‖π‖ ^ k :=
    fun k x => mem_closedBall_zero_iff
  have hsmallpow : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ‖π‖ ^ n < ε :=
    fun ε hε => exists_pow_lt_of_lt_one hε hsmall
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Filter.hasBasis_iff]
    intro t
    constructor
    · intro ht
      obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
      obtain ⟨n, hn⟩ := hsmallpow ε hε
      refine ⟨(n : ℤ), trivial, fun x hx => hεt ?_⟩
      rw [mem_ball_zero_iff]
      rw [hmem, zpow_natCast] at hx
      exact lt_of_le_of_lt hx hn
    · rintro ⟨i, -, hi⟩
      exact Filter.mem_of_superset (Metric.closedBall_mem_nhds _ (zpow_pos hq0 i)) hi
  · intro k
    apply Metric.closedBall_subset_closedBall
    rw [zpow_add_one₀ (ne_of_gt hq0)]
    exact mul_le_of_le_one_right (le_of_lt (zpow_pos hq0 k)) (le_of_lt hsmall)
  · intro k
    exact ⟨IsUltrametricDist.isOpen_closedBall _ (ne_of_gt (zpow_pos hq0 k)),
      Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  · apply Set.eq_univ_of_forall
    intro x
    have h1 : 1 < ‖π‖⁻¹ := (one_lt_inv₀ hq0).mpr hsmall
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ h1
    refine Set.mem_iUnion.mpr ⟨-(n : ℤ), ?_⟩
    rw [hmem, zpow_neg, zpow_natCast, ← inv_pow]
    exact le_of_lt hn
  · apply Set.eq_singleton_iff_unique_mem.mpr
    constructor
    · refine Set.mem_iInter.mpr fun k => ?_
      rw [hmem, norm_zero]
      exact le_of_lt (zpow_pos hq0 k)
    · intro x hx
      by_contra hne
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hne
      obtain ⟨n, hn⟩ := hsmallpow ‖x‖ hx0
      have hxn := (hmem (n : ℤ) x).mp (Set.mem_iInter.mp hx (n : ℤ))
      rw [zpow_natCast] at hxn
      exact absurd (lt_of_le_of_lt hxn hn) (lt_irrefl _)
