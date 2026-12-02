import OMAStatements.S_mo_138237
import Mathlib

/-!
Given generators `F`, take the rectangles with left side `F i` and right side the hyperedges
containing `F i`. Conversely, given rectangles, the left sides generate: a hyperedge is the union
of the left sides of the rectangles whose right side contains it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_138237.main := by
  intro V E k
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F, fun i => {e | F i ⊆ e.val}, fun x e => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨I, hI⟩ := hF e.val e.property
      rw [hI] at hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
      refine ⟨i, hxi, ?_⟩
      change F i ⊆ e.val
      rw [hI]
      exact Set.subset_biUnion_of_mem hi
    · rintro ⟨i, hxi, hie⟩
      exact hie hxi
  · rintro ⟨L, R, h⟩
    refine ⟨L, fun e he => ⟨{i | (⟨e, he⟩ : E) ∈ R i}, ?_⟩⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi, hi⟩ := (h x ⟨e, he⟩).mp hx
      exact Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
    · intro hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
      exact (h x ⟨e, he⟩).mpr ⟨i, hxi, hi⟩
