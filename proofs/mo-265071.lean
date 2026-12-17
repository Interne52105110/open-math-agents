import OMAStatements.S_mo_265071
import Mathlib

/-!
Pull the Serre pairing back along the fully faithful shift. A finite basis identifies the resulting dual with its underlying space.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_265071.main := by
  intro k _ C _ _ _ s t _ _ fin ser
  let e (Y Z : C) : (Y ⟶ Z) ≃ₗ[k] (s.functor.obj Y ⟶ s.functor.obj Z) :=
    LinearEquiv.ofBijective (s.functor.mapLinearMap k)
      ⟨s.functor.map_injective, s.functor.map_surjective⟩
  let p (X Y : C) : (X ⟶ s.functor.obj Y) ≃ₗ[k] Module.Dual k (Y ⟶ t.functor.obj X) :=
    (ser.pairing X (s.functor.obj Y)).trans (e Y (t.functor.obj X)).dualMap
  refine ⟨⟨p, ?_⟩, ?_⟩
  · intro X X' Y Y' a b f g
    change ser.pairing X' (s.functor.obj Y') (a ≫ f ≫ s.functor.map b) (s.functor.map g) =
      ser.pairing X (s.functor.obj Y) f (s.functor.map (b ≫ g ≫ t.functor.map a))
    rw [ser.natural, s.functor.map_comp, s.functor.map_comp]
    rfl
  · intro X Y
    have := fin Y (t.functor.obj X)
    exact ⟨(p X Y).trans (Module.finBasis k (Y ⟶ t.functor.obj X)).toDualEquiv.symm⟩
