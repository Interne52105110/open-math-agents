import OMAStatements.S_mo_76167
import Mathlib

/-!
Glue by a dependent conditional, then use a constant on the complement for extension. Disjointify the sequence in its natural order.
-/

theorem OMA.solution : type_of% @OMA.S_mo_76167.main := by
  classical
  intro X Y _ _
  refine ⟨?_, ?_, ?_⟩
  · intro A hA f g hf hg
    refine ⟨_, ⟨hf.dite hg hA, ?_, ?_⟩, ?_⟩
    · intro x
      exact dif_pos x.property
    · intro x
      exact dif_neg x.property
    · rintro k ⟨-, hk, hl⟩
      funext x
      by_cases hx : x ∈ A
      · rw [dif_pos hx]
        exact hk ⟨x, hx⟩
      · rw [dif_neg hx]
        exact hl ⟨x, hx⟩
  · intro A hA y f hf
    refine ⟨_, hf.dite (g := fun _ => y) measurable_const hA, ?_, ?_⟩
    · intro x
      exact dif_pos x.property
    · intro x hx
      exact dif_neg hx
  · intro U hU
    exact ⟨disjointed U, MeasurableSet.disjointed hU, disjointed_le U,
      disjoint_disjointed U, iUnion_disjointed⟩
