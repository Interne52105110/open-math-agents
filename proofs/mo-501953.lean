import OMAStatements.S_mo_501953
import Mathlib

/-!
Take `A` to be the type of all arrows `Σ X Y, X ⟶ Y` itself, with the identity equivalence, and
define the four relations by the required formulas. For the last claim, an equality of arrows in the
sigma type gives equality of source, target and morphism, so the composite recorded by `m` is
`f ≫ g`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_501953.main := by
  intro C _
  refine ⟨Σ X Y : C, X ⟶ Y, Equiv.refl _, {q | q.1.1 = q.2}, {q | q.1.2.1 = q.2},
    {q | q.2 = ⟨q.1, q.1, 𝟙 q.1⟩},
    {q | ∃ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z),
      q.1 = ⟨X, Y, f⟩ ∧ q.2.1 = ⟨Y, Z, g⟩ ∧ q.2.2 = ⟨X, Z, f ≫ g⟩},
    fun a X => Iff.rfl, fun a Y => Iff.rfl, fun X a => Iff.rfl, fun a b c => Iff.rfl, ?_⟩
  intro X Y Z f g h
  constructor
  · rintro ⟨X', Y', Z', f', g', h1, h2, h3⟩
    have e1 : (⟨X, Y, f⟩ : Σ X Y : C, X ⟶ Y) = ⟨X', Y', f'⟩ := h1
    have e2 : (⟨Y, Z, g⟩ : Σ X Y : C, X ⟶ Y) = ⟨Y', Z', g'⟩ := h2
    have e3 : (⟨X, Z, h⟩ : Σ X Y : C, X ⟶ Y) = ⟨X', Z', f' ≫ g'⟩ := h3
    cases e1
    cases e2
    cases e3
    rfl
  · rintro rfl
    exact ⟨X, Y, Z, f, g, rfl, rfl, rfl⟩
