import OMAStatements.S_mo_84305
import Mathlib

/-!
Every edge joins two vertices of the same weak component, so the component partition has all
edges inside. A partition P has all edges inside iff every edge is P-related, iff (by induction
on walks) reachability implies P-relatedness, i.e. the component partition refines P.
-/

theorem OMA.solution : type_of% @OMA.S_mo_84305.main := by
  intro V _ _ E
  have count : ∀ (P : Setoid V) [DecidableRel P.r],
      (OMA.S_mo_84305.inside E P = E.card ∧ OMA.S_mo_84305.outside E P = 0) ↔
        ∀ e ∈ E, P e.1 e.2 := by
    intro P _
    unfold OMA.S_mo_84305.inside OMA.S_mo_84305.outside
    rw [Finset.card_filter_eq_iff, Finset.card_filter_eq_zero_iff]
    simp only [not_not, and_self]
  have K : ∀ e ∈ E, (OMA.S_mo_84305.partition E) e.1 e.2 := by
    rintro ⟨x, y⟩ he
    show (OMA.S_mo_84305.weakGraph E).Reachable x y
    by_cases hxy : x = y
    · subst hxy
      exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      rw [OMA.S_mo_84305.weakGraph, SimpleGraph.fromRel_adj]
      exact ⟨hxy, Or.inl he⟩
  have h1 := (count (OMA.S_mo_84305.partition E)).2 K
  refine ⟨h1.1, h1.2, fun P _ => ?_⟩
  rw [count P, Setoid.le_def]
  constructor
  · intro hP x y hr
    obtain ⟨w⟩ := (show (OMA.S_mo_84305.weakGraph E).Reachable x y from hr)
    clear hr
    induction w with
    | nil => exact P.iseqv.refl _
    | cons h _ ih =>
      rw [OMA.S_mo_84305.weakGraph, SimpleGraph.fromRel_adj] at h
      obtain ⟨_, h | h⟩ := h
      · exact P.iseqv.trans (hP _ h) ih
      · exact P.iseqv.trans (P.iseqv.symm (hP _ h)) ih
  · intro hle e he
    exact hle (K e he)
