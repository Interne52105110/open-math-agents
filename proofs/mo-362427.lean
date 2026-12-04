import OMAStatements.S_mo_362427
import Mathlib

/-!
Part 1: the cycle graph on `Fin 4`. Part 2: summing degrees gives as many edges as vertices;
a vertex `v`, its two neighbours `a, b` and the second neighbour `c` of `a` are four distinct
vertices (no triangles forces `c ≠ b`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_362427.main := by
  refine ⟨⟨SimpleGraph.cycleGraph 4, inferInstance, ?_⟩, ?_⟩
  · unfold OMA.S_mo_362427.CircleFlag
    refine ⟨⟨SimpleGraph.cycleGraph_connected, fun v => SimpleGraph.cycleGraph_degree_three_le, ?_⟩, ?_⟩
    · decide
    · have hs := (SimpleGraph.cycleGraph 4).sum_degrees_eq_twice_card_edges
      simp only [SimpleGraph.cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul] at hs
      omega
  · intro V _ G _ hG
    classical
    obtain ⟨hconn, hdeg, htri⟩ := hG
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    obtain ⟨v⟩ := hconn.nonempty
    have h2 : (G.neighborFinset v).card = 2 := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg v
    obtain ⟨a, b, hab, hvab⟩ := Finset.card_eq_two.mp h2
    have hva : G.Adj v a := by rw [← G.mem_neighborFinset, hvab]; simp
    have hvb : G.Adj v b := by rw [← G.mem_neighborFinset, hvab]; simp
    have h2a : (G.neighborFinset a).card = 2 := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg a
    obtain ⟨p, q, hpq, hapq⟩ := Finset.card_eq_two.mp h2a
    have hav : v ∈ G.neighborFinset a := by rw [G.mem_neighborFinset]; exact hva.symm
    rw [hapq] at hav
    obtain ⟨c, hac, hcv⟩ : ∃ c, G.Adj a c ∧ c ≠ v := by
      rcases Finset.mem_insert.mp hav with h | h
      · refine ⟨q, ?_, ?_⟩
        · rw [← G.mem_neighborFinset, hapq]; simp
        · rw [h]; exact hpq.symm
      · rw [Finset.mem_singleton] at h
        refine ⟨p, ?_, ?_⟩
        · rw [← G.mem_neighborFinset, hapq]; simp
        · rw [h]; exact hpq
    have hcb : c ≠ b := by
      intro h
      rw [h] at hac
      exact htri v a b hva hac hvb.symm
    have hca : c ≠ a := (G.ne_of_adj hac).symm
    have hva' : v ≠ a := G.ne_of_adj hva
    have hvb' : v ≠ b := G.ne_of_adj hvb
    have e3 : ({b, c} : Finset V).card = 2 := Finset.card_pair hcb.symm
    have e2 : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, e3]
      simp [hab, hca.symm]
    have e1 : ({v, a, b, c} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, e2]
      simp [hva', hvb', hcv.symm]
    have hle := Finset.card_le_univ ({v, a, b, c} : Finset V)
    omega
