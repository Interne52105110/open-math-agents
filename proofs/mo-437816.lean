import OMAStatements.S_mo_437816
import Mathlib

/-!
In a discrete category every morphism has equal endpoints, so an equivalence with a discrete
category turns every morphism `x ⟶ y` into a morphism `y ⟶ x` (transport the equality of the
images back through the inverse functor and the unit). In `Ana` there is a morphism from the
constant `false` object to the constant `true` object, but none in the other direction.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_437816.main := by
  rintro ⟨C, cat, a, b, ⟨e⟩⟩
  have key : ∀ x y : OMA.S_mo_437816.Ana, (x ⟶ y) → Nonempty (y ⟶ x) := by
    intro x y f
    have h : e.functor.obj y = e.functor.obj x :=
      (Discrete.ext (Discrete.eq_of_hom (e.functor.map f))).symm
    exact ⟨e.unit.app y ≫ e.inverse.map (eqToHom h) ≫ e.unitInv.app x⟩
  obtain ⟨g⟩ := key ⟨PUnit, ⟨PUnit.unit⟩, fun _ => false, fun _ _ => le_rfl⟩
    ⟨PUnit, ⟨PUnit.unit⟩, fun _ => true, fun _ _ => le_rfl⟩
    ⟨PUnit.unit, fun _ _ => Bool.false_le _⟩
  have g' : OMA.S_mo_437816.Trans _ _ := g
  have h2 : (true : Bool) ≤ false := g'.component PUnit.unit PUnit.unit
  exact absurd h2 (by decide)
