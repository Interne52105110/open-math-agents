import OMAStatements.S_arxiv_2403_17098
import Mathlib

/-!
First `H i 0 = 0`. The partial refinement over a finset does not change when the finset is
enlarged by indices where the element vanishes, so all three refinements can be computed over
the union of the supports of `x` and `y`. Over a fixed finset the identity is a finite
computation: expand `H` and `B`, and split the double sum of `B (x_i) (y_j)` into the parts
`i < j`, `i = j` and `j < i`, the last one being turned into the cross term with symmetry.
-/

open scoped DirectSum in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_17098.main := by
  intro V _ W _ B H hB hH x y
  classical
  have H0 : ∀ i, H i 0 = 0 := by
    intro i
    have h := hH i 0 0
    have hb : B (DirectSum.of V i 0) (DirectSum.of V i 0) = 0 := by simp
    rw [add_zero, hb, add_zero] at h
    calc H i 0 = H i 0 + H i 0 - H i 0 := by abel
      _ = H i 0 - H i 0 := by rw [← h]
      _ = 0 := sub_self _
  have ext0 : ∀ (z : ⨁ i, V i) (s t : Finset ℤ), s ⊆ t → (∀ i, z i ≠ 0 → i ∈ s) →
      OMA.S_arxiv_2403_17098.partialRefinement V B H s z =
        OMA.S_arxiv_2403_17098.partialRefinement V B H t z := by
    intro z s t hst hz
    have hz0 : ∀ i ∈ t, i ∉ s → z i = 0 := fun i _ his => by
      by_contra h
      exact his (hz i h)
    unfold OMA.S_arxiv_2403_17098.partialRefinement
    have inner : ∀ i ∈ s, (∑ j ∈ s, if i < j then
        B (DirectSum.of V i (z i)) (DirectSum.of V j (z j)) else 0) =
        ∑ j ∈ t, if i < j then B (DirectSum.of V i (z i)) (DirectSum.of V j (z j)) else 0 :=
      fun i _ => Finset.sum_subset hst fun j hj hjs => by
        rw [hz0 j hj hjs]
        simp
    have h1 : ∑ i ∈ s, H i (z i) = ∑ i ∈ t, H i (z i) :=
      Finset.sum_subset hst fun i hi his => by rw [hz0 i hi his, H0]
    have h2 : (∑ i ∈ s, ∑ j ∈ t, if i < j then
        B (DirectSum.of V i (z i)) (DirectSum.of V j (z j)) else 0) =
        ∑ i ∈ t, ∑ j ∈ t, if i < j then
          B (DirectSum.of V i (z i)) (DirectSum.of V j (z j)) else 0 :=
      Finset.sum_subset hst fun i hi his => Finset.sum_eq_zero fun j _ => by
        rw [hz0 i hi his]
        simp
    rw [h1, Finset.sum_congr rfl inner, h2]
  have ext : ∀ (z : ⨁ i, V i) (s t : Finset ℤ), (∀ i, z i ≠ 0 → i ∈ s) →
      (∀ i, z i ≠ 0 → i ∈ t) →
      OMA.S_arxiv_2403_17098.partialRefinement V B H s z =
        OMA.S_arxiv_2403_17098.partialRefinement V B H t z :=
    fun z s t hs ht => (ext0 z s (s ∪ t) Finset.subset_union_left hs).trans
      (ext0 z t (s ∪ t) Finset.subset_union_right ht).symm
  have key : ∀ s : Finset ℤ, OMA.S_arxiv_2403_17098.partialRefinement V B H s (x + y) =
      OMA.S_arxiv_2403_17098.partialRefinement V B H s x +
        OMA.S_arxiv_2403_17098.partialRefinement V B H s y +
        ∑ i ∈ s, ∑ j ∈ s, B (DirectSum.of V i (x i)) (DirectSum.of V j (y j)) := by
    intro s
    have e1 : ∀ i j, (if i < j then
        B (DirectSum.of V i ((x + y) i)) (DirectSum.of V j ((x + y) j)) else 0) =
        ((if i < j then B (DirectSum.of V i (x i)) (DirectSum.of V j (x j)) else 0) +
          (if i < j then B (DirectSum.of V i (y i)) (DirectSum.of V j (y j)) else 0)) +
        ((if i < j then B (DirectSum.of V i (x i)) (DirectSum.of V j (y j)) else 0) +
          (if i < j then B (DirectSum.of V j (x j)) (DirectSum.of V i (y i)) else 0)) := by
      intro i j
      split_ifs
      · rw [DirectSum.add_apply, DirectSum.add_apply, hB (DirectSum.of V j (x j))]
        simp only [map_add, AddMonoidHom.add_apply]
        abel
      · simp
    have hyx : (∑ i ∈ s, ∑ j ∈ s, if i < j then
        B (DirectSum.of V j (x j)) (DirectSum.of V i (y i)) else 0) =
        ∑ i ∈ s, ∑ j ∈ s, if j < i then
          B (DirectSum.of V i (x i)) (DirectSum.of V j (y j)) else 0 :=
      Finset.sum_comm
    have hD : (∑ i ∈ s, B (DirectSum.of V i (x i)) (DirectSum.of V i (y i))) =
        ∑ i ∈ s, ∑ j ∈ s, if i = j then
          B (DirectSum.of V i (x i)) (DirectSum.of V j (y j)) else 0 :=
      Finset.sum_congr rfl fun i hi => by rw [Finset.sum_ite_eq, if_pos hi]
    have hT : (∑ i ∈ s, ∑ j ∈ s, B (DirectSum.of V i (x i)) (DirectSum.of V j (y j))) =
        (∑ i ∈ s, ∑ j ∈ s, if i < j then
          B (DirectSum.of V i (x i)) (DirectSum.of V j (y j)) else 0) +
        (∑ i ∈ s, B (DirectSum.of V i (x i)) (DirectSum.of V i (y i))) +
        ∑ i ∈ s, ∑ j ∈ s, if i < j then
          B (DirectSum.of V j (x j)) (DirectSum.of V i (y i)) else 0 := by
      rw [hyx, hD, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · rw [if_pos h, if_neg h.ne, if_neg (lt_asymm h), add_zero, add_zero]
      · subst h
        rw [if_neg (lt_irrefl _), if_pos rfl, zero_add, add_zero]
      · rw [if_neg (lt_asymm h), if_neg h.ne', if_pos h, zero_add, zero_add]
    unfold OMA.S_arxiv_2403_17098.partialRefinement
    simp only [e1]
    simp only [DirectSum.add_apply, hH, Finset.sum_add_distrib]
    rw [hT]
    abel
  have hT1 : ∀ i, x i ≠ 0 → i ∈ x.support ∪ y.support :=
    fun i h => Finset.mem_union_left _ (DFinsupp.mem_support_iff.mpr h)
  have hT2 : ∀ i, y i ≠ 0 → i ∈ x.support ∪ y.support :=
    fun i h => Finset.mem_union_right _ (DFinsupp.mem_support_iff.mpr h)
  have hT3 : ∀ i, (x + y) i ≠ 0 → i ∈ x.support ∪ y.support := by
    intro i h
    rw [DirectSum.add_apply] at h
    by_cases hx : x i = 0
    · rw [hx, zero_add] at h
      exact hT2 i h
    · exact hT1 i hx
  have r : ∀ z : ⨁ i, V i, (∀ i, z i ≠ 0 → i ∈ x.support ∪ y.support) →
      OMA.S_arxiv_2403_17098.refinement V B H z =
        OMA.S_arxiv_2403_17098.partialRefinement V B H (x.support ∪ y.support) z := by
    intro z hz
    unfold OMA.S_arxiv_2403_17098.refinement
    refine ext z _ _ ?_ hz
    intro i h
    exact DFinsupp.mem_support_iff.mpr h
  have hsum : ∀ z : ⨁ i, V i, (∀ i, z i ≠ 0 → i ∈ x.support ∪ y.support) →
      ∑ i ∈ x.support ∪ y.support, DirectSum.of V i (z i) = z := by
    intro z hz
    have e : ∑ i ∈ z.support, DirectSum.of V i (z i) =
        ∑ i ∈ x.support ∪ y.support, DirectSum.of V i (z i) :=
      Finset.sum_subset (fun i h => hz i (DFinsupp.mem_support_iff.mp h)) fun i _ hi => by
        rw [DFinsupp.notMem_support_iff.mp hi, map_zero]
    rw [← e]
    exact DirectSum.sum_support_of z
  have hBxy : B x y = ∑ i ∈ x.support ∪ y.support, ∑ j ∈ x.support ∪ y.support,
      B (DirectSum.of V i (x i)) (DirectSum.of V j (y j)) := by
    calc B x y = B (∑ i ∈ x.support ∪ y.support, DirectSum.of V i (x i))
          (∑ j ∈ x.support ∪ y.support, DirectSum.of V j (y j)) := by
          rw [hsum x hT1, hsum y hT2]
      _ = _ := by
          rw [map_sum B, AddMonoidHom.finsetSum_apply]
          exact Finset.sum_congr rfl fun i _ => map_sum _ _ _
  rw [r (x + y) hT3, r x hT1, r y hT2, key, hBxy]
