import OMAStatements.S_mo_313748
import Mathlib

/-!
Lift isomorphisms through the core. Essential surjectivity on arrows gives fullness after correcting the endpoints. Lifting a square with identity sides gives faithfulness.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_313748.main := by
  intro C D _ _ F _ _
  have lift {X Y : C} (i : F.obj X ≅ F.obj Y) : ∃ f : X ⟶ Y, F.map f = i.hom := by
    obtain ⟨f, hf⟩ := F.core.map_surjective
      (show F.core.obj ⟨X⟩ ⟶ F.core.obj ⟨Y⟩ from ⟨i⟩)
    exact ⟨f.iso.hom, congrArg (fun u => u.iso.hom) hf⟩
  have reflect {X : C} (i : X ≅ X) (hi : F.map i.hom = 𝟙 _) : i.hom = 𝟙 X := by
    let u : (⟨X⟩ : Core C) ⟶ ⟨X⟩ := ⟨i⟩
    have hu : u = 𝟙 _ := F.core.map_injective (by
      rw [F.core.map_id]
      exact Core.hom_ext hi)
    exact congrArg (fun v => v.iso.hom) hu
  constructor
  · constructor
    intro X Y f g h
    let i : F.mapArrow.obj (Arrow.mk f) ≅ F.mapArrow.obj (Arrow.mk g) :=
      Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
        change 𝟙 _ ≫ F.map g = F.map f ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, h])
    obtain ⟨s, hs⟩ := F.mapArrow.core.map_surjective
      (show F.mapArrow.core.obj ⟨Arrow.mk f⟩ ⟶ F.mapArrow.core.obj ⟨Arrow.mk g⟩ from ⟨i⟩)
    let e : Arrow.mk f ≅ Arrow.mk g := s.iso
    have hl : e.hom.left = 𝟙 X := reflect (X := X) (Arrow.leftFunc.mapIso e)
      (congrArg (fun u => u.iso.hom.left) hs)
    have hr : e.hom.right = 𝟙 Y := reflect (X := Y) (Arrow.rightFunc.mapIso e)
      (congrArg (fun u => u.iso.hom.right) hs)
    have w := Arrow.w e.hom
    rw [hl, hr] at w
    change 𝟙 X ≫ g = f ≫ 𝟙 Y at w
    rw [Category.id_comp, Category.comp_id] at w
    exact w.symm
  · constructor
    intro X Y f
    let a := (F.mapArrow.core.objPreimage ⟨Arrow.mk f⟩).of
    let e : F.mapArrow.obj a ≅ Arrow.mk f :=
      (F.mapArrow.core.objObjPreimageIso ⟨Arrow.mk f⟩).hom.iso
    obtain ⟨l, hl⟩ := lift (X := X) (Y := a.left) (Arrow.leftFunc.mapIso e.symm)
    obtain ⟨r, hr⟩ := lift (X := a.right) (Y := Y) (Arrow.rightFunc.mapIso e)
    refine ⟨l ≫ a.hom ≫ r, ?_⟩
    rw [F.map_comp, F.map_comp, hl, hr]
    exact (Arrow.iso_w e).symm
  · constructor
    intro Y
    exact ⟨(F.core.objPreimage ⟨Y⟩).of, ⟨(F.core.objObjPreimageIso ⟨Y⟩).hom.iso⟩⟩
