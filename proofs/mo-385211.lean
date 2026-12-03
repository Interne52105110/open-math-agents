import OMAStatements.S_mo_385211
import Mathlib

/-!
The one-element ring Z receives a map from and sends a map to every object of the category of
nonunital commutative rings (zero maps, and maps to the point). Transporting along a putative
equivalence with the opposite category, the scheme S corresponding to Z receives a morphism from
every scheme and sends one to the empty scheme. Composing, the nonempty scheme Spec ℤ would map
to the empty scheme, which is impossible.
-/

open CategoryTheory AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_385211.main := by
  rintro ⟨E⟩
  let W0 := (E.functor.obj (∅ : Scheme)).unop
  let Z : type_of% W0 := { carrier := PUnit }
  have hfrom : ∀ W : type_of% W0, Nonempty (Z ⟶ W) := fun W =>
    ⟨(show Z.carrier →ₙ+* W.carrier from
      { toFun := fun _ => 0
        map_mul' := fun _ _ => (mul_zero 0).symm
        map_zero' := rfl
        map_add' := fun _ _ => (add_zero 0).symm })⟩
  have hto : ∀ W : type_of% W0, Nonempty (W ⟶ Z) := fun W =>
    ⟨(show W.carrier →ₙ+* Z.carrier from
      { toFun := fun _ => PUnit.unit
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl })⟩
  let S := E.inverse.obj (Opposite.op Z)
  have h1 : ∀ X : type_of% S, Nonempty (X ⟶ S) := fun X => by
    obtain ⟨g⟩ := hfrom (E.functor.obj X).unop
    exact ⟨E.unit.app X ≫ E.inverse.map g.op⟩
  have h2 : Nonempty (S ⟶ (∅ : type_of% S)) := by
    obtain ⟨g⟩ := hto (E.functor.obj ∅).unop
    exact ⟨E.inverse.map g.op ≫ E.unitInv.app ∅⟩
  obtain ⟨a⟩ := h1 (Spec (CommRingCat.of (ULift ℤ)))
  obtain ⟨b⟩ := h2
  exact isEmptyElim ((a ≫ b) (Classical.arbitrary _))
