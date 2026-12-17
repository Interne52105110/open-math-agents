import OMAStatements.S_mo_144713
import Mathlib

/-!
The entire remainder tends to zero at infinity and hence vanishes by Liouville.
Induct on the recursion budget, allowing it to exceed the cardinality.
-/

open OMA.S_mo_144713 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_144713.main := by
  classical
  intro F h0 hh ht
  have recF (S : Finset ℂ) (z : ℂ) (hz : z ∉ S) :
      F (insert z S) = ∑ w ∈ S, F (S.erase w) / (z-w)^2 := by
    obtain ⟨H,hH,he⟩ := hh S
    have hs : Tendsto (fun u => ∑ w ∈ S, F (S.erase w) / (u-w)^2)
        (cocompact ℂ) (𝓝 0) := by
      have hw (w : ℂ) (_ : w ∈ S) :
          Tendsto (fun u : ℂ => F (S.erase w) / (u-w)^2) (cocompact ℂ) (𝓝 0) := by
        have hd : Tendsto (fun u : ℂ => u-w) (cocompact ℂ) (Bornology.cobounded ℂ) := by
          apply (Metric.tendsto_dist_right_atTop_iff 0).mp
          simpa [dist_eq_norm] using tendsto_dist_right_cocompact_atTop w
        simpa [Function.comp_def, div_eq_mul_inv] using
          (((tendsto_inv₀_cobounded.comp hd).pow 2).const_mul (F (S.erase w)))
      simpa using tendsto_finsetSum S hw
    have hl : Tendsto H (cocompact ℂ) (𝓝 0) := by
      have hr := (ht S).sub hs
      rw [sub_zero] at hr
      apply hr.congr'
      filter_upwards [S.finite_toSet.isCompact.compl_mem_cocompact] with u hu
      exact (congrArg (· - _) (he u hu)).trans (add_sub_cancel_left _ _)
    rw [he z hz, hH.apply_eq_of_tendsto_cocompact z hl, add_zero]
  refine ⟨recF, fun S => ?_⟩
  suffices ∀ k : ℕ, ∀ T : Finset ℂ, T.card ≤ k → F T = wick k T from
    this _ S le_rfl
  intro k
  induction k with
  | zero =>
    intro T ht'
    have hT := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht')
    simp [hT, wick, h0]
  | succ k ih =>
    intro T ht'
    rw [wick]
    split
    next h =>
      have hr := recF (T.erase h.choose) h.choose (Finset.notMem_erase _ _)
      rw [Finset.insert_erase h.choose_spec] at hr
      rw [hr]
      apply Finset.sum_congr rfl
      intro w _
      rw [ih _ (by
        have hu : ((T.erase h.choose).erase w).card ≤ (T.erase h.choose).card := Finset.card_erase_le
        rw [Finset.card_erase_of_mem h.choose_spec] at hu
        omega)]
    next h =>
      rw [Finset.not_nonempty_iff_eq_empty.mp h, h0]
