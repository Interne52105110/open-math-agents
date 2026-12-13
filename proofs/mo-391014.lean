import OMAStatements.S_mo_391014
import Mathlib

/-!
The constant polynomial detects the empty set. Every polynomial is bounded on the hull
by its original supremum. The polynomial X minus the center separates a ball from its exterior.
-/

open OMA.S_mo_391014 in
theorem OMA.solution : type_of% @OMA.S_mo_391014.main := by
  have empty : polyHull ∅ = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    have e := hz 1
    norm_num at e
  have bound (K : Set ℂ) (h : IsCompact K) (p : Polynomial ℂ) :
      BddAbove ((fun w => ‖p.eval w‖) '' K) := (h.image p.continuous.norm).bddAbove
  have inc (K : Set ℂ) (h : IsCompact K) : K ⊆ polyHull K := by
    intro z hz p
    exact le_csSup (bound K h p) ⟨z, hz, rfl⟩
  refine ⟨inc, ?_, ?_, ?_⟩
  · intro K L hL h
    rcases K.eq_empty_or_nonempty with rfl | hn
    · rw [empty]
      exact Set.empty_subset _
    intro z hz p
    exact (hz p).trans (csSup_le (hn.image _) (by
      rintro _ ⟨w, hw, rfl⟩
      exact inc L hL (h hw) p))
  · intro K hK
    apply Set.Subset.antisymm
    · rcases (polyHull K).eq_empty_or_nonempty with e | hn
      · rw [e, empty]
      intro z hz p
      exact (hz p).trans (csSup_le (hn.image _) (by
        rintro _ ⟨w, hw, rfl⟩
        exact hw p))
    · intro z hz p
      exact le_csSup ⟨sSup ((fun w => ‖p.eval w‖) '' K), by
        rintro _ ⟨w, hw, rfl⟩
        exact hw p⟩ ⟨z, hz, rfl⟩
  · intro c r
    apply Set.Subset.antisymm _ (inc _ (isCompact_closedBall c r))
    rcases (Metric.closedBall c r).eq_empty_or_nonempty with e | hn
    · rw [e, empty]
    intro z hz
    have he := hz (Polynomial.X - Polynomial.C c)
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at he
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact he.trans (csSup_le (hn.image _) (by
      rintro _ ⟨w, hw, rfl⟩
      rwa [Metric.mem_closedBall, dist_eq_norm] at hw))
