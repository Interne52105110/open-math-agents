import OMAStatements.S_mo_475232
import Mathlib

/-!
Every character kills commutators. The abelianization map itself
is a character whose kernel is exactly the commutator subgroup.
-/

theorem OMA.solution : type_of% @OMA.S_mo_475232.main := by
  intro N _
  refine ⟨fun _ _ χ => Abelianization.commutator_subset_ker χ, ?_⟩
  intro x
  constructor
  · intro hx A _ χ
    exact Abelianization.commutator_subset_ker χ hx
  · intro h
    rw [← Abelianization.ker_of N]
    exact h (Abelianization N) Abelianization.of
