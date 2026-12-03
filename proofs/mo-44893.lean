import OMAStatements.S_mo_44893
import Mathlib

/-!
If Yoneda preserved the coproduct `PUnit ⊕ PUnit`, evaluating the image cocone at `PEmpty` (which
preserves colimits) would give a colimit cocone in `Type` whose apex `PEmpty ⟶ PUnit ⊕ PUnit` has a
single element. The cocone into `Bool` sending the left summand to `true` and the right one to
`false` then forces `true = false`.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_44893.main := by
  intro h
  have hy := isColimitOfPreserves (yoneda (C := Type)) (Types.binaryCoproductColimit PUnit PUnit)
  have he := isColimitOfPreserves
    ((evaluation Typeᵒᵖ Type).obj (Opposite.op (PEmpty : Type))) hy
  let K : Discrete WalkingPair ⥤ Type :=
    (pair (PUnit : Type) (PUnit : Type) ⋙ yoneda (C := Type)) ⋙
      (evaluation Typeᵒᵖ Type).obj (Opposite.op (PEmpty : Type))
  let s : Cocone K :=
    { pt := Bool
      ι := Discrete.natTrans (fun j => TypeCat.ofHom (fun _ => WalkingPair.equivBool j.as)) }
  let x0 : (PEmpty : Type) ⟶ (PUnit : Type) := Types.isInitialPEmpty.to _
  let y0 : (PEmpty : Type) ⟶ (PUnit ⊕ PUnit : Type) := Types.isInitialPEmpty.to _
  have hA : ∀ z : (PEmpty : Type) ⟶ (PUnit ⊕ PUnit : Type), he.desc s z = he.desc s y0 := by
    intro z
    rw [Types.isInitialPEmpty.hom_ext z y0]
  have e1 := ConcreteCategory.congr_hom (he.fac s ⟨WalkingPair.left⟩) x0
  have e2 := ConcreteCategory.congr_hom (he.fac s ⟨WalkingPair.right⟩) x0
  let c' := ((evaluation Typeᵒᵖ Type).obj (Opposite.op (PEmpty : Type))).mapCocone
    ((yoneda (C := Type)).mapCocone (Types.binaryCoproductCocone PUnit PUnit))
  have e1' : he.desc s (c'.ι.app ⟨WalkingPair.left⟩ x0) = true := e1
  have e2' : he.desc s (c'.ι.app ⟨WalkingPair.right⟩ x0) = false := e2
  have e3 : (true : Bool) = false :=
    e1'.symm.trans ((hA _).trans ((hA _).symm.trans e2'))
  exact Bool.noConfusion e3
