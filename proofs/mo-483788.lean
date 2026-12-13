import OMAStatements.S_mo_483788
import Mathlib

/-!
The two summands give the coloring. Splitting each neighbor count
across the sum type leaves exactly one nonzero contribution.
-/

open OMA.S_mo_483788 in
theorem OMA.solution : type_of% @OMA.S_mo_483788.main := by
  intro V _ _ E _
  refine ⟨⟨Sum.elim (fun _ => false) (fun _ => true), ?_⟩, ?_, ?_, ?_, ⟨Equiv.refl _⟩⟩
  · rintro (u | u) (v | v) h
    · exact False.elim h
    · simp
    · simp
    · exact False.elim h
  · ext (u | u) (v | v) <;> rfl
  · intro u
    rw [Finset.card_filter, Fintype.sum_sum_type]
    simp [bipartiteDouble]
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : E u i <;> simp [h]
  · intro v
    rw [Finset.card_filter, Fintype.sum_sum_type]
    simp [bipartiteDouble]
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : E i v <;> simp [h]
