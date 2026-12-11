import OMAStatements.S_mo_16125
import Mathlib

/-!
The counts of the occupied bins are at least 1 and sum to n. Expanding log (c/n) = log c - log n
gives the closed form; each term (c/n) log (c/n) is nonpositive since 0 ≤ c/n ≤ 1, and
each c log c is nonnegative since c ≥ 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_16125.main := by
  intro s hs w _ bins n entropy
  have hn : 0 < n := by
    show (0 : ℝ) < (s.card : ℝ)
    exact_mod_cast hs.card_pos
  have hc : ∀ k ∈ bins, 1 ≤ OMA.S_mo_16125.count s w k := by
    intro k hk
    obtain ⟨x, hx, hxk⟩ := Finset.mem_image.mp hk
    have h1 : 1 ≤ (s.filter (fun x => OMA.S_mo_16125.bin w x = k)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxk⟩⟩
    show (1 : ℝ) ≤ ((s.filter (fun x => OMA.S_mo_16125.bin w x = k)).card : ℝ)
    exact_mod_cast h1
  have hle : ∀ k, OMA.S_mo_16125.count s w k ≤ n := by
    intro k
    show ((s.filter (fun x => OMA.S_mo_16125.bin w x = k)).card : ℝ) ≤ (s.card : ℝ)
    exact_mod_cast Finset.card_filter_le _ _
  have hsum : ∑ k ∈ bins, OMA.S_mo_16125.count s w k = n := by
    have h := congrArg (Nat.cast : ℕ → ℝ)
      (Finset.card_eq_sum_card_image (OMA.S_mo_16125.bin w) s)
    rw [Nat.cast_sum] at h
    exact h.symm
  have h1 : ∑ k ∈ bins, (OMA.S_mo_16125.count s w k / n) *
        Real.log (OMA.S_mo_16125.count s w k / n) =
      (∑ k ∈ bins, OMA.S_mo_16125.count s w k * Real.log (OMA.S_mo_16125.count s w k)) / n -
        Real.log n := by
    have h : ∀ k ∈ bins, (OMA.S_mo_16125.count s w k / n) *
        Real.log (OMA.S_mo_16125.count s w k / n) =
        (OMA.S_mo_16125.count s w k * Real.log (OMA.S_mo_16125.count s w k)) / n -
          OMA.S_mo_16125.count s w k / n * Real.log n := by
      intro k hk
      have h0 := hc k hk
      rw [Real.log_div (ne_of_gt (by linarith)) hn.ne']
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      ← Finset.sum_div, hsum, div_self hn.ne', one_mul]
  have hT : 0 ≤ ∑ k ∈ bins,
      OMA.S_mo_16125.count s w k * Real.log (OMA.S_mo_16125.count s w k) :=
    Finset.sum_nonneg (fun k hk =>
      mul_nonneg (by have h0 := hc k hk; linarith) (Real.log_nonneg (hc k hk)))
  have hneg : entropy = -(∑ k ∈ bins, (OMA.S_mo_16125.count s w k / n) *
        Real.log (OMA.S_mo_16125.count s w k / n)) := rfl
  have hE : entropy = Real.log n -
      (∑ k ∈ bins, OMA.S_mo_16125.count s w k * Real.log (OMA.S_mo_16125.count s w k)) / n := by
    rw [hneg, h1]
    ring
  refine ⟨hE, ?_, ?_⟩
  · rw [hneg]
    refine neg_nonneg.mpr (Finset.sum_nonpos (fun k hk => ?_))
    have h0 := hc k hk
    have h2 : 0 ≤ OMA.S_mo_16125.count s w k / n := div_nonneg (by linarith) hn.le
    have h3 : OMA.S_mo_16125.count s w k / n ≤ 1 := by
      rw [div_le_one hn]
      exact hle k
    exact mul_nonpos_of_nonneg_of_nonpos h2 (Real.log_nonpos h2 h3)
  · rw [hE]
    have h4 := div_nonneg hT hn.le
    linarith
