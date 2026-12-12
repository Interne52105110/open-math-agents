import OMAStatements.S_mo_361594
import Mathlib

/-!
A generator below another generator must coincide with it.
In an upward closed family, minimize cardinality among members below a given set.
-/

open OMA.S_mo_361594 in
theorem OMA.solution : type_of% @OMA.S_mo_361594.main := by
  intro n
  have mem (A : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
      x ∈ upClosure A ↔ ∃ y ∈ A, y ⊆ x := by simp [upClosure]
  constructor
  · intro A
    constructor
    · intro x hx y hxy
      obtain ⟨z, hz, hzx⟩ := (mem _ _).mp hx
      exact (mem _ _).mpr ⟨z, hz, hzx.trans hxy⟩
    · ext x
      rw [minElts, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hmin⟩
        obtain ⟨z, hz, hzx⟩ := (mem _ _).mp hx
        rwa [← hmin z ((mem _ _).mpr ⟨z, hz, Finset.Subset.refl _⟩) hzx]
      · intro hx
        refine ⟨(mem _ _).mpr ⟨x, hx, Finset.Subset.refl _⟩, ?_⟩
        intro y hy hyx
        obtain ⟨z, hz, hzy⟩ := (mem _ _).mp hy
        obtain rfl := A.2 z hz x hx (hzy.trans hyx)
        exact Finset.Subset.antisymm hyx hzy
  · intro U
    constructor
    · intro x hx y hy hxy
      exact (Finset.mem_filter.mp hy).2 x (Finset.mem_filter.mp hx).1 hxy
    · ext x
      rw [mem]
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact U.2 y (Finset.mem_filter.mp hy).1 x hyx
      · intro hx
        let S := U.1.filter fun y => y ⊆ x
        obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image S Finset.card
          ⟨x, Finset.mem_filter.mpr ⟨hx, Finset.Subset.refl _⟩⟩
        obtain ⟨hyU, hyx⟩ := Finset.mem_filter.mp hy
        refine ⟨y, Finset.mem_filter.mpr ⟨hyU, ?_⟩, hyx⟩
        intro z hz hzy
        exact Finset.eq_of_subset_of_card_le hzy
          (hmin z (Finset.mem_filter.mpr ⟨hz, hzy.trans hyx⟩))
