import OMAStatements.S_mo_28636
import Mathlib

/-!
A point of the representable is an arrow to the representing object. Opposing the category of elements gives exactly the slice triangles.
-/

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_28636.main := by
  intro D _ d
  let F : (yoneda.obj d).Elementsᵒᵖ ⥤ Over d :=
    { obj := fun X => Over.mk X.unop.2
      map := fun f => Over.homMk f.unop.1.unop f.unop.2
      map_id := by intro X; exact Over.OverMorphism.ext rfl
      map_comp := by intros; exact Over.OverMorphism.ext rfl }
  let G : Over d ⥤ (yoneda.obj d).Elementsᵒᵖ :=
    { obj := fun X => op (⟨op X.left, X.hom⟩ : (yoneda.obj d).Elements)
      map := fun f => (CategoryOfElements.homMk _ _ f.left.op (Over.w f)).op
      map_id := by intro X; rfl
      map_comp := by intros; rfl }
  let e : (yoneda.obj d).Elementsᵒᵖ ≌ Over d :=
    { functor := F
      inverse := G
      unitIso := Iso.refl _
      counitIso := Iso.refl _ }
  exact ⟨e, ⟨Iso.refl _⟩⟩
