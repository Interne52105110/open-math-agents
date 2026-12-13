import OMAStatements.S_mo_347312
import Mathlib

/-!
Give both object types a unique arrow between every pair.
The second assertion follows by evaluating the commuting triangle.
-/

open CategoryTheory OMA.S_mo_347312 in
theorem OMA.solution : type_of% @OMA.S_mo_347312.main := by
  intro k _ A _ _
  constructor
  · let pa : SmallCategory (PAObj k A) :=
      { Hom := fun _ _ => Unit
        id := fun _ => ()
        comp := fun _ _ => ()
        id_comp := by intros; rfl
        comp_id := by intros; rfl
        assoc := by intros; rfl }
    let cu : SmallCategory (CUObj k A) :=
      { Hom := fun _ _ => Unit
        id := fun _ => ()
        comp := fun _ _ => ()
        id_comp := by intros; rfl
        comp_id := by intros; rfl
        assoc := by intros; rfl }
    refine ⟨pa, cu, ?_⟩
    let F : CUObj k A ⥤ PAObj k A :=
      { obj := CUObj.base
        map := fun _ => ()
        map_id := by intros; rfl
        map_comp := by intros; rfl }
    refine ⟨F, fun _ => rfl, ?_⟩
    intro X Y f g _
    exact @Subsingleton.elim Unit _ f g
  · intro X Y f
    rw [← f.map_elem]
    exact DFunLike.congr_fun f.toPA.comm X.elem
