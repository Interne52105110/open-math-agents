import OMAStatements.S_mo_20135
import Mathlib

/-!
Forward: a cycle in the induced graph on `s` maps to a cycle of `G` of the same length, which is
at least `g`, while its support tail is a duplicate-free list of elements of `s`, of length at most
`s.card < g`. Backward: a cycle of `G` of length below `g` lifts (`Walk.induce`) to a cycle of the
graph induced on its support, a set with at most `w.length < g` elements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_20135.main := by
  classical
  intro V G g
  constructor
  · intro h s hs v c hc
    have key : (c.map (SimpleGraph.Embedding.induce (s : Set V)).toHom).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective
        (f := (SimpleGraph.Embedding.induce (s : Set V)).toHom)
        (SimpleGraph.Embedding.induce (G := G) (s : Set V)).injective).2 hc
    have h1 := SimpleGraph.le_egirth.1 h _ _ key
    rw [SimpleGraph.Walk.length_map] at h1
    have h2 : g ≤ c.length := by exact_mod_cast h1
    have hnd : (c.support.tail.map Subtype.val).Nodup := hc.support_nodup.map Subtype.val_injective
    have hsub : (c.support.tail.map Subtype.val).toFinset ⊆ s := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.2
    have h3 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at h3
    simp only [List.length_map, List.length_tail, SimpleGraph.Walk.length_support] at h3
    omega
  · intro h
    rw [SimpleGraph.le_egirth]
    intro a w hw
    by_contra hlt
    rw [not_le] at hlt
    have hl : w.length < g := by exact_mod_cast hlt
    have ha : a ∈ w.support.tail := SimpleGraph.Walk.end_mem_tail_support hw.not_nil
    have hw' : ∀ x ∈ w.support, x ∈ ((w.support.tail.toFinset : Finset V) : Set V) := by
      intro x hx
      rw [← SimpleGraph.Walk.cons_tail_support] at hx
      simp only [Finset.mem_coe, List.mem_toFinset]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact hx
    have hcard : w.support.tail.toFinset.card < g := by
      have := List.toFinset_card_le w.support.tail
      simp only [List.length_tail, SimpleGraph.Walk.length_support] at this
      omega
    have key : ((w.induce _ hw').map
        (SimpleGraph.Embedding.induce ((w.support.tail.toFinset : Finset V) : Set V)).toHom).IsCycle := by
      rw [SimpleGraph.Walk.map_induce]
      exact hw
    exact h _ hcard (w.induce _ hw')
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective
        (f := (SimpleGraph.Embedding.induce ((w.support.tail.toFinset : Finset V) : Set V)).toHom)
        (SimpleGraph.Embedding.induce (G := G) ((w.support.tail.toFinset : Finset V) : Set V)).injective).1 key)
