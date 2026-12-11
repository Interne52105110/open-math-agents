import OMAStatements.S_mo_179798
import Mathlib

/-!
Disproof. Every monad T is an internal category (objects = the identity comonad, arrows = T,
cotensor = T o T). Take the category with objects Bool and a unique arrow x -> y exactly when
(x = true -> y = true) (the poset false < true), and T the constant endofunctor at true. All
hom-types are subsingletons, so every law holds. A Frobenius structure on T would give a counit
T false = true -> false, which does not exist.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179798.main) := by
  intro h
  have hs : ∀ (x y : Bool) (f g : PLift (x = true → y = true)), f = g :=
    fun _ _ ⟨_⟩ ⟨_⟩ => rfl
  let C : OMA.S_mo_179798.SmallCat :=
    { Obj := Bool
      Hom := fun x y => PLift (x = true → y = true)
      id := fun _ => PLift.up (fun e => e)
      comp := fun f g => PLift.up (fun e => g.down (f.down e))
      id_comp := fun _ => hs _ _ _ _
      comp_id := fun _ => hs _ _ _ _
      comp_assoc := fun _ _ _ => hs _ _ _ _ }
  let T : OMA.S_mo_179798.Endo C :=
    { obj := fun _ => true
      map := fun _ => PLift.up (fun e => e)
      map_id := fun _ => hs _ _ _ _
      map_comp := fun _ _ => hs _ _ _ _ }
  let W : OMA.S_mo_179798.ComonadOn C (OMA.S_mo_179798.Endo.id C) :=
    { counit := ⟨fun _ => PLift.up (fun e => e), fun _ => hs _ _ _ _⟩
      comul := ⟨fun _ => PLift.up (fun e => e), fun _ => hs _ _ _ _⟩
      left_counit := fun _ => hs _ _ _ _
      right_counit := fun _ => hs _ _ _ _
      coassoc := fun _ => hs _ _ _ _ }
  let Bi : OMA.S_mo_179798.Bicomodule C (OMA.S_mo_179798.Endo.id C) W T :=
    { coactL := ⟨fun _ => PLift.up (fun e => e), fun _ => hs _ _ _ _⟩
      coactR := ⟨fun _ => PLift.up (fun e => e), fun _ => hs _ _ _ _⟩
      counitL := fun _ => hs _ _ _ _
      counitR := fun _ => hs _ _ _ _
      coassocL := fun _ => hs _ _ _ _
      coassocR := fun _ => hs _ _ _ _
      compat := fun _ => hs _ _ _ _ }
  let I : OMA.S_mo_179798.InternalCategory C :=
    { ob := OMA.S_mo_179798.Endo.id C
      obComonad := W
      arr := T
      arrBicom := Bi
      cotensor :=
        { obj := OMA.S_mo_179798.Endo.comp C T T
          incl := ⟨fun _ => PLift.up (fun e => e), fun _ => hs _ _ _ _⟩
          cond := fun _ => hs _ _ _ _
          lift := fun _ k _ => ⟨fun A => PLift.up (fun e => (k.app A).down e), fun _ => hs _ _ _ _⟩
          lift_fac := fun _ _ _ _ => hs _ _ _ _
          lift_uniq := fun _ _ _ _ _ => hs _ _ _ _ }
      idArr := ⟨fun _ => PLift.up (fun _ => rfl), fun _ => hs _ _ _ _⟩
      idArr_coactL := fun _ => hs _ _ _ _
      idArr_coactR := fun _ => hs _ _ _ _
      compArr := ⟨fun _ => PLift.up (fun e => e), fun _ => hs _ _ _ _⟩
      left_id := fun _ _ _ => hs _ _ _ _
      right_id := fun _ _ _ => hs _ _ _ _
      assoc := fun _ _ _ _ _ _ _ _ _ _ _ => hs _ _ _ _ }
  obtain ⟨F⟩ := h C I
  exact Bool.false_ne_true ((F.toComonad.counit.app false).down rfl)
