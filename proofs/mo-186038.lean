import OMAStatements.S_mo_186038
import Mathlib

/-!
Take `f x` to be the statement that `x` is infinite. Two nested sets differing only on a finite
block are both infinite or both finite. But `∅ ⊆ univ` and only the second is infinite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_186038.main := by
  refine ⟨fun x => x.Infinite, ?_, ?_⟩
  · intro block x y hxy h
    apply propext
    show x.Infinite ↔ y.Infinite
    constructor
    · intro hx
      exact hx.mono hxy
    · intro hy
      by_contra hx
      rw [Set.not_infinite] at hx
      refine hy ((hx.union block.finite_toSet).subset ?_)
      intro n hn
      by_cases hb : n ∈ block
      · exact Or.inr hb
      · exact Or.inl ((h n hb).mpr hn)
  · intro h
    have h1 := h ∅ Set.univ (Set.empty_subset _)
    exact (Eq.mpr h1 Set.infinite_univ) Set.finite_empty
