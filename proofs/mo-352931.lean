import OMAStatements.S_mo_352931
import Mathlib

/-!
A complete graph on a nonempty vertex set is connected. Given adjacent vertices `u` and `v`, the
vertex set has more than two elements, so some vertex `w` differs from both, and `w` is adjacent to
both in the complete graph.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352931.main := by
  intro V _ hV
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨SimpleGraph.connected_top, ?_⟩
  intro u v _
  have h : ∃ w, w ∉ ({u, v} : Finset V) := by
    by_contra hcon
    have hall : ∀ w, w ∈ ({u, v} : Finset V) := fun w => by_contra fun hw => hcon ⟨w, hw⟩
    have h1 := Finset.card_le_card (s := Finset.univ) (t := ({u, v} : Finset V))
      (fun w _ => hall w)
    have h2 := Finset.card_le_two (a := u) (b := v)
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨w, hw⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact ⟨w, (SimpleGraph.top_adj u w).mpr (Ne.symm hw.1),
    (SimpleGraph.top_adj v w).mpr (Ne.symm hw.2)⟩
