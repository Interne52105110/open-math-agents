import OMAStatements.S_mo_228056
import Mathlib

/-!
At x = 0 each equation reads c i = 0, and at x = 1 it reads a i + b i + c i = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228056.main := by
  intro I a b c
  constructor
  · rintro ⟨x, hx | hx, h⟩
    · subst hx
      exact Or.inl fun i => by linear_combination h i
    · subst hx
      exact Or.inr fun i => by linear_combination h i
  · rintro (h | h)
    · exact ⟨0, Or.inl rfl, fun i => by linear_combination h i⟩
    · exact ⟨1, Or.inr rfl, fun i => by linear_combination h i⟩
