import OMAStatements.S_mo_290917
import Mathlib

/-!
A left Kan extension is an initial object of the category of left extensions. Forward:
Mathlib's hom equivalence of a left Kan extension is exactly the map β ↦ η ≫ (g ◁ β).
Backward: surjectivity gives the morphism to any other extension and injectivity gives its
uniqueness, so the extension is initial.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_290917.main := by
  intro A B C _ _ _ f g h η
  constructor
  · intro _ k
    exact (h.homEquivOfIsLeftKanExtension η k).bijective
  · intro hb
    have hs : ∀ (k : C ⥤ B) (b : f ⟶ g ⋙ k),
        ∃ β : h ⟶ k, η ≫ Functor.whiskerLeft g β = b := fun k b => (hb k).2 b
    choose d hd using hs
    refine ⟨⟨Limits.IsInitial.ofUniqueHom
      (fun Y => StructuredArrow.homMk (d Y.right Y.hom) (hd Y.right Y.hom)) ?_⟩⟩
    intro Y m
    apply StructuredArrow.hom_ext
    exact (hb Y.right).1 ((StructuredArrow.w m).trans (hd Y.right Y.hom).symm)
