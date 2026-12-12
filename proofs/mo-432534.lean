import OMAStatements.S_mo_432534
import Mathlib

/-!
Recover the arrow from the image of the identity. The slice triangle for the map to the identity determines every other object, and the projection determines every morphism.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_432534.main := by
  intro C _ c d
  let I : Over c := Over.mk (𝟙 c)
  let recover : {H : Over c ⥤ Over d // H ⋙ Over.forget d = Over.forget c} → (c ⟶ d) :=
    fun H => eqToHom (Functor.congr_obj H.2 I).symm ≫ (H.1.obj I).hom
  constructor
  · intro f g h
    have e := congrArg recover h
    change 𝟙 c ≫ 𝟙 c ≫ f = 𝟙 c ≫ 𝟙 c ≫ g at e
    simpa using e
  · rintro ⟨H, h⟩
    let f := recover ⟨H, h⟩
    refine ⟨f, Subtype.ext ?_⟩
    change Over.map f = H
    symm
    have he : ∀ X Y : Over d, ∀ e : X.left = Y.left, X.hom = eqToHom e ≫ Y.hom → X = Y := by
      rintro ⟨x, ⟨⟨⟩⟩, a⟩ ⟨y, ⟨⟨⟩⟩, b⟩ e
      change x = y at e
      subst y
      change a = 𝟙 x ≫ b → _
      rw [Category.id_comp]
      rintro rfl
      rfl
    have ho : ∀ X, H.obj X = (Over.map f).obj X := by
      intro X
      apply he _ _ (Functor.congr_obj h X)
      let m : X ⟶ I := Over.homMk X.hom (Category.comp_id _)
      rw [← Over.w (H.map m)]
      have hm : (H.map m).left = eqToHom (Functor.congr_obj h X) ≫ X.hom ≫
          eqToHom (Functor.congr_obj h I).symm := Functor.congr_hom h m
      rw [hm]
      have assoc4 : ∀ {U V W T Z : C} (a : U ⟶ V) (b : V ⟶ W) (p : W ⟶ T) (q : T ⟶ Z),
          (a ≫ b ≫ p) ≫ q = a ≫ b ≫ p ≫ q := by intros; simp only [Category.assoc]
      exact assoc4 (eqToHom (Functor.congr_obj h X)) X.hom
        (eqToHom (Functor.congr_obj h I).symm) (H.obj I).hom
    refine CategoryTheory.Functor.ext ho ?_
    intro X Y m
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
    exact Functor.congr_hom h m
