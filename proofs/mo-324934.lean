import OMAStatements.S_mo_324934
import Mathlib

/-!
Enumerate a countable preimage by compact singletons. Apply the universal property to inclusion and the strong property to the whole line.
-/

open OMA.S_mo_324934 in
theorem OMA.solution : type_of% @OMA.S_mo_324934.main := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · intro hx P _ _ f _ hi A ha
    refine ⟨A, ?_, Set.inter_eq_self_of_subset_left ha⟩
    rcases A.eq_empty_or_nonempty with h | h
    · exact ⟨fun _ => ∅, fun _ => isCompact_empty, by simp [h]⟩
    obtain ⟨g, hg⟩ := ((hx.preimage hi).mono ha).exists_eq_range h
    exact ⟨fun n => {g n}, fun _ => isCompact_singleton, by
      rw [hg]
      ext x
      simp [Set.mem_range, eq_comm]⟩
  · intro hu P hp
    exact hu P Subtype.val continuous_subtype_val Subtype.val_injective
  · intro hs A ha
    let P : Set ℝ := Set.univ
    obtain ⟨C, ⟨K, hk, hC⟩, he⟩ := hs P isClosed_univ.polishSpace
      (Subtype.val ⁻¹' A) (Set.preimage_mono ha)
    refine ⟨Subtype.val '' C, ⟨fun n => Subtype.val '' K n,
      fun n => (hk n).image continuous_subtype_val, by rw [hC, Set.image_iUnion]⟩, ?_⟩
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      have hy' : y ∈ C ∩ Subtype.val ⁻¹' X := ⟨hy, hx⟩
      rw [he] at hy'
      exact hy'
    · intro hx
      let y : P := ⟨x, Set.mem_univ _⟩
      have hy : y ∈ C ∩ Subtype.val ⁻¹' X := by rw [he]; exact hx
      exact ⟨⟨y, hy.1, rfl⟩, ha hx⟩
