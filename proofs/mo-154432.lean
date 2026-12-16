import OMAStatements.S_mo_154432
import Mathlib

/-!
Color each interaction by a covering row. Conversely each color gives consistent
symbols on all its used columns, and unused columns can take the zero symbol.
-/

open OMA.S_mo_154432 in
theorem OMA.solution : type_of% @OMA.S_mo_154432.main := by
  classical
  intro n k v t hv
  constructor
  · rintro ⟨A, hA⟩
    unfold Covers at hA
    choose c hc using hA
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    rintro p q ⟨j, hp, hq, hn⟩ he
    apply hn
    rw [← hc p ⟨j, hp⟩, ← hc q ⟨j, hq⟩, he]
  · rintro ⟨c⟩
    have rows : ∀ i : Fin n, ∀ j : Fin k, ∃ a : Fin v,
        ∀ p : Interaction k v t, c p = i → ∀ h : j ∈ p.cols, a = p.symbol ⟨j, h⟩ := by
      intro i j
      by_cases h : ∃ p : Interaction k v t, c p = i ∧ j ∈ p.cols
      · obtain ⟨p, hp, hj⟩ := h
        refine ⟨p.symbol ⟨j, hj⟩, ?_⟩
        intro q hq hqj
        by_contra hn
        exact c.valid (show (conflictGraph k v t).Adj p q from ⟨j, hj, hqj, hn⟩)
          (hp.trans hq.symm)
      · exact ⟨⟨0, hv⟩, fun p hp hj => (h ⟨p, hp, hj⟩).elim⟩
    choose A hA using rows
    exact ⟨A, fun p => ⟨c p, fun j => hA (c p) j.val p rfl j.property⟩⟩
