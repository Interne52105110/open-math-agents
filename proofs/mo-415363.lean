import OMAStatements.S_mo_415363
import Mathlib

/-!
Part 1 (Cantor): with `A = X` and `Y'` the power set of `Σ Y, (Y ⟶ X)`, the equivalence `i` would give
an injection `s ↦ ⟨Y, i.symm s⟩` from that power set into `Σ Y, (Y ⟶ X)`.
Part 2: in `(Type u)ᵒᵖ`, maps `A ⟶ op PUnit` are elements of `A.unop`. Take `Y = op Y'`, `f` given by
`y ↦ f' y` evaluated at the point, `i` evaluation at the point, and for the universal property
`v z = i (v' (point z))`; everything is checked pointwise.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_415363.main := by
  refine ⟨?_, ?_⟩
  · intro C _ X h
    obtain ⟨Y, _, i, _, _⟩ := h X (Set (Σ Z : C, (Z ⟶ X))) (fun _ => 𝟙 X)
    exact Function.cantor_injective (Sigma.mk Y ∘ i.symm)
      (sigma_mk_injective.comp i.symm.injective)
  · intro A Y' f'
    refine ⟨Opposite.op Y', (TypeCat.ofHom fun y => (f' y).unop PUnit.unit).op,
      ⟨fun a => a.unop PUnit.unit, fun y => (TypeCat.ofHom fun _ => y).op, ?_, ?_⟩, ?_, ?_⟩
    · intro a
      apply Quiver.Hom.unop_inj
      apply ConcreteCategory.hom_ext
      intro x
      cases x
      rfl
    · intro y
      rfl
    · intro a
      apply Quiver.Hom.unop_inj
      apply ConcreteCategory.hom_ext
      intro x
      cases x
      rfl
    · intro Z g v' hv
      refine ⟨(TypeCat.ofHom fun z => (v' (TypeCat.ofHom fun _ => z).op).unop PUnit.unit).op,
        ⟨?_, ?_⟩, ?_⟩
      · apply Quiver.Hom.unop_inj
        apply ConcreteCategory.hom_ext
        intro z
        have hz := hv (TypeCat.ofHom fun _ => z).op
        exact ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop hz) PUnit.unit
      · intro a
        have ha : (TypeCat.ofHom fun _ => a.unop PUnit.unit).op = a := by
          apply Quiver.Hom.unop_inj
          apply ConcreteCategory.hom_ext
          intro x
          cases x
          rfl
        apply Quiver.Hom.unop_inj
        apply ConcreteCategory.hom_ext
        intro x
        cases x
        show (v' a).unop PUnit.unit =
          (v' (TypeCat.ofHom fun _ => a.unop PUnit.unit).op).unop PUnit.unit
        rw [ha]
      · rintro w ⟨-, hw⟩
        apply Quiver.Hom.unop_inj
        apply ConcreteCategory.hom_ext
        intro z
        have hz := hw (TypeCat.ofHom fun _ => z).op
        exact (ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop hz) PUnit.unit).symm
