import OMAStatements.S_mo_226482
import Mathlib

/-!
Extend filters by Ultrafilter.of. A finite member forces a principal
ultrafilter, while the hyperfilter excludes every singleton.
-/

theorem OMA.solution : type_of% @OMA.S_mo_226482.main := by
  refine ⟨fun _ F _ => ⟨Ultrafilter.of F, Ultrafilter.of_le F⟩, ?_, ?_⟩
  · intro α U
    have a : (∃ x, U = pure x) → ∃ x : α, ({x} : Set α) ∈ U := by
      rintro ⟨x, rfl⟩
      exact ⟨x, Ultrafilter.mem_pure.mpr rfl⟩
    have b : (∃ x : α, ({x} : Set α) ∈ U) → ∃ s : Set α, s.Finite ∧ s ∈ U := by
      rintro ⟨x, hx⟩
      exact ⟨_, Set.finite_singleton x, hx⟩
    have c : (∃ s : Set α, s.Finite ∧ s ∈ U) → ∃ x, U = pure x := by
      rintro ⟨s, hs, hu⟩
      obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hs hu
      exact ⟨x, hx⟩
    exact ⟨⟨a, c ∘ b⟩, ⟨b ∘ a, c⟩⟩
  · intro α _
    refine ⟨Filter.hyperfilter α, Filter.hyperfilter_le_cofinite, ?_⟩
    intro x h
    apply (Set.finite_singleton x).notMem_hyperfilter
    rw [h]
    exact Ultrafilter.mem_pure.mpr rfl
