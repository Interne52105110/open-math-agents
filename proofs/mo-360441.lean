import OMAStatements.S_mo_360441
import Mathlib

/-!
Under p12 = p13 = 0 the Pluecker quadric reduces to p14 * p23 = 0, which is
p14 = 0 or p23 = 0 by `mul_eq_zero`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_360441.main := by
  intro p12 p13 p14 p23 p24 p34
  constructor
  · rintro ⟨h1, h2, h3⟩
    subst h1 h2
    have h : p14 * p23 = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl ⟨rfl, rfl, h⟩
    · exact Or.inr ⟨rfl, rfl, h⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> subst h1 h2 <;> exact ⟨rfl, rfl, by simp [h3]⟩
