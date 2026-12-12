import OMAStatements.S_mo_444125
import Mathlib

/-!
Part 1: each displacement `r ↦ dist (π k) (P (γ k (ℓ + r)))` is 1-Lipschitz, and the family is
bounded above for each `r` (continuous in `k` on a compact space), so its supremum satisfies
`f r ≤ f s + dist r s`.
Part 2: continuity induction. If some `t ≥ 0` fails, let `s` be the infimum of the failures.
`Q` holds on `[0, s)`, hence at `s` by closedness (or `Q 0`), so on `[0, s + ε]` by the
extension step, contradicting the choice of `s`.
-/

open OMA.S_mo_444125 in
theorem OMA.solution : type_of% @OMA.S_mo_444125.main := by
  refine ⟨?_, ?_⟩
  · intro M K _ _ _ _ P π γ ℓ hP hπ hγc hγL
    have hbdd : ∀ x : ℝ, BddAbove (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + x))))) :=
      fun x => (isCompact_range (hπ.dist (hP.continuous.comp (hγc (ℓ + x))))).bddAbove
    apply LipschitzWith.of_le_add
    intro r s
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    show dist (π k) (P (γ k (ℓ + r))) ≤ _
    have h1 : dist (P (γ k (ℓ + r))) (P (γ k (ℓ + s))) ≤ dist r s := by
      have a := hP.dist_le_mul (γ k (ℓ + r)) (γ k (ℓ + s))
      have b := (hγL k).dist_le_mul (ℓ + r) (ℓ + s)
      rw [dist_add_left] at b
      simp only [NNReal.coe_one, one_mul] at a b
      linarith
    have h2 := dist_triangle (π k) (P (γ k (ℓ + s))) (P (γ k (ℓ + r)))
    have h3 : dist (π k) (P (γ k (ℓ + s))) ≤
        sSup (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + s))))) :=
      le_csSup (hbdd s) ⟨k, rfl⟩
    rw [dist_comm (P (γ k (ℓ + s)))] at h2
    linarith
  · intro Q hQ0 hcl hext t ht
    by_contra hnt
    have hSne : ({u : ℝ | 0 ≤ u ∧ ¬ Q u}).Nonempty := ⟨t, ht, hnt⟩
    have hSbdd : BddBelow {u : ℝ | 0 ≤ u ∧ ¬ Q u} := ⟨0, fun u hu => hu.1⟩
    have hs0 : 0 ≤ sInf {u : ℝ | 0 ≤ u ∧ ¬ Q u} := le_csInf hSne (fun u hu => hu.1)
    have hlt : ∀ u, 0 ≤ u → u < sInf {u : ℝ | 0 ≤ u ∧ ¬ Q u} → Q u := by
      intro u hu hus
      by_contra hq
      exact absurd (csInf_le hSbdd ⟨hu, hq⟩) (not_le.mpr hus)
    have hQs : Q (sInf {u : ℝ | 0 ≤ u ∧ ¬ Q u}) := by
      rcases eq_or_lt_of_le hs0 with h | h
      · rw [← h]
        exact hQ0
      · have hsub : Set.Ico 0 (sInf {u : ℝ | 0 ≤ u ∧ ¬ Q u}) ⊆ {u : ℝ | 0 ≤ u ∧ Q u} :=
          fun u hu => ⟨hu.1, hlt u hu.1 hu.2⟩
        have hmem : sInf {u : ℝ | 0 ≤ u ∧ ¬ Q u} ∈
            closure (Set.Ico 0 (sInf {u : ℝ | 0 ≤ u ∧ ¬ Q u})) := by
          rw [closure_Ico h.ne]
          exact ⟨hs0, le_rfl⟩
        exact (hcl.closure_subset_iff.mpr hsub hmem).2
    have hall : ∀ u, 0 ≤ u → u ≤ sInf {u : ℝ | 0 ≤ u ∧ ¬ Q u} → Q u := by
      intro u hu hus
      rcases eq_or_lt_of_le hus with h | h
      · rw [h]
        exact hQs
      · exact hlt u hu h
    obtain ⟨ε, hε, hQε⟩ := hext _ hs0 hall
    obtain ⟨u, hu, hus⟩ := exists_lt_of_csInf_lt hSne
      (show sInf {u : ℝ | 0 ≤ u ∧ ¬ Q u} < sInf {u : ℝ | 0 ≤ u ∧ ¬ Q u} + ε by linarith)
    exact hu.2 (hQε u hu.1 hus.le)
