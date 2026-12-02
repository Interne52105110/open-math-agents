import OMAStatements.S_mo_466169
import Mathlib

/-!
Fix a coordinate `z`. (i) The map `A ↦ A.erase z` sends every family into the `2^(n-1)` subsets
avoiding `z`, so a family with more members has two distinct sets with the same image; one of
them is the other plus `z`, which is a directed edge inside the family, so both maximal degrees are
at least one. (ii) The odd-size subsets are in bijection with the subsets avoiding `z` through the
same map, so adding the empty set gives `2^(n-1) + 1` sets. Two odd sets are never joined by an
edge, so every in-neighbour is the empty set and the maximal in-degree is one, while the empty set
has the out-neighbour `{z}`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466169.main := by
  intro n hn
  obtain ⟨z⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let P : Finset (Finset (Fin n)) := (Finset.univ.erase z).powerset
  have hP : P.card = 2 ^ (n - 1) := by
    simp [P, Finset.card_powerset, Finset.card_erase_of_mem]
  have hmaps : ∀ A : Finset (Fin n), A.erase z ∈ P := fun A =>
    Finset.mem_powerset.mpr (Finset.erase_subset_erase z (Finset.subset_univ A))
  have hpair : ∀ x y : Finset (Fin n), x.erase z = y.erase z → x ≠ y → z ∉ x →
      z ∈ y ∧ y = insert z x := by
    intro x y hxy hne hx
    have hy : z ∈ y := by
      by_contra hy
      exact hne (by rw [← Finset.erase_eq_of_notMem hx, hxy, Finset.erase_eq_of_notMem hy])
    refine ⟨hy, ?_⟩
    rw [← Finset.insert_erase hy, ← hxy, Finset.erase_eq_of_notMem hx]
  have hedge : ∀ (S : Finset (Finset (Fin n))) (x y : Finset (Fin n)), x ∈ S → y ∈ S →
      OMA.S_mo_466169.dirEdge x y →
      1 ≤ OMA.S_mo_466169.maxInDeg S ∧ 1 ≤ OMA.S_mo_466169.maxOutDeg S := by
    intro S x y hx hy he
    constructor
    · have h1 : 0 < OMA.S_mo_466169.inDeg S y := by
        unfold OMA.S_mo_466169.inDeg
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, he⟩⟩
      have h2 : OMA.S_mo_466169.inDeg S y ≤ OMA.S_mo_466169.maxInDeg S := by
        unfold OMA.S_mo_466169.maxInDeg
        exact Finset.le_sup hy
      omega
    · have h1 : 0 < OMA.S_mo_466169.outDeg S x := by
        unfold OMA.S_mo_466169.outDeg
        exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, he⟩⟩
      have h2 : OMA.S_mo_466169.outDeg S x ≤ OMA.S_mo_466169.maxOutDeg S := by
        unfold OMA.S_mo_466169.maxOutDeg
        exact Finset.le_sup hx
      omega
  constructor
  · intro S hS
    obtain ⟨x, hx, y, hy, hne, hxy⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := S) (t := P) (f := fun A => A.erase z)
        (by rw [hP]; exact hS) (fun A _ => hmaps A)
    have hxy' : x.erase z = y.erase z := hxy
    by_cases hzx : z ∈ x
    · have hzy : z ∉ y := fun hzy =>
        hne (by rw [← Finset.insert_erase hzx, ← Finset.insert_erase hzy, hxy'])
      obtain ⟨-, he⟩ := hpair y x hxy'.symm (Ne.symm hne) hzy
      obtain ⟨h1, h2⟩ := hedge S y x hy hx ⟨z, hzy, he⟩
      exact le_min h1 h2
    · obtain ⟨-, he⟩ := hpair x y hxy' hne hzx
      obtain ⟨h1, h2⟩ := hedge S x y hx hy ⟨z, hzx, he⟩
      exact le_min h1 h2
  · let Od : Finset (Finset (Fin n)) := Finset.univ.filter (fun A => A.card % 2 = 1)
    have hOd : Od.card = P.card := by
      apply Finset.card_nbij (fun A => A.erase z)
      · intro A _
        exact hmaps A
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        have hxy' : x.erase z = y.erase z := hxy
        by_contra hne
        by_cases hzx : z ∈ x
        · have hzy : z ∉ y := fun hzy =>
            hne (by rw [← Finset.insert_erase hzx, ← Finset.insert_erase hzy, hxy'])
          obtain ⟨-, he⟩ := hpair y x hxy'.symm (Ne.symm hne) hzy
          rw [he, Finset.card_insert_of_notMem hzy] at hx'
          omega
        · obtain ⟨-, he⟩ := hpair x y hxy' hne hzx
          rw [he, Finset.card_insert_of_notMem hzx] at hy'
          omega
      · intro C hC
        have hzC : z ∉ C := fun h => by
          have := Finset.mem_powerset.mp (Finset.mem_coe.mp hC) h
          simp at this
        by_cases hc : C.card % 2 = 1
        · refine ⟨C, ?_, Finset.erase_eq_of_notMem hzC⟩
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hc⟩
        · refine ⟨insert z C, ?_, Finset.erase_insert hzC⟩
          rw [Finset.mem_coe, Finset.mem_filter, Finset.card_insert_of_notMem hzC]
          exact ⟨Finset.mem_univ _, by omega⟩
    let S : Finset (Finset (Fin n)) := insert ∅ Od
    have h0 : (∅ : Finset (Fin n)) ∉ Od := by simp [Od]
    refine ⟨S, by rw [Finset.card_insert_of_notMem h0, hOd, hP], ?_⟩
    have hzS : ({z} : Finset (Fin n)) ∈ S := Finset.mem_insert_of_mem (by simp [Od])
    have h0S : (∅ : Finset (Fin n)) ∈ S := Finset.mem_insert_self _ _
    have hE : OMA.S_mo_466169.dirEdge (∅ : Finset (Fin n)) {z} :=
      ⟨z, Finset.notMem_empty z, by simp⟩
    obtain ⟨hin, hout⟩ := hedge S ∅ {z} h0S hzS hE
    have hle : OMA.S_mo_466169.maxInDeg S ≤ 1 := by
      unfold OMA.S_mo_466169.maxInDeg
      apply Finset.sup_le
      intro v hv
      have key : ∀ u, u ∈ S → OMA.S_mo_466169.dirEdge u v → u = ∅ := by
        rintro u hu ⟨i, hi, hvu⟩
        rcases Finset.mem_insert.mp hu with h | h
        · exact h
        · exfalso
          have hu' := (Finset.mem_filter.mp h).2
          rcases Finset.mem_insert.mp hv with hv' | hv'
          · rw [hvu] at hv'
            exact Finset.insert_ne_empty i u hv'
          · have hv'' := (Finset.mem_filter.mp hv').2
            rw [hvu, Finset.card_insert_of_notMem hi] at hv''
            omega
      unfold OMA.S_mo_466169.inDeg
      apply Finset.card_le_one.mpr
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      rw [key a ha.1 ha.2, key b hb.1 hb.2]
    rw [le_antisymm hle hin]
    exact min_eq_left hout
