import OMAStatements.S_mo_335510
import Mathlib

/-!
Map composites into the target category. The middle arrow has both a left
and a right inverse, which coincide by associativity.
-/

open OMA.S_mo_335510 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_335510.main := by
  intro C D _ _ L
  simp only [CategoryTheory.Functor.map_comp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f hf
    infer_instance
  · intro X Y Z f g hf hg
    infer_instance
  · intro X Y Z f g h hf
    exact IsIso.of_isIso_comp_left (L.map f) (L.map g)
  · intro X Y Z f g h hg
    exact IsIso.of_isIso_comp_right (L.map f) (L.map g)
  intro W X Y Z f g h hfg hgh
  let l := inv (L.map f ≫ L.map g) ≫ L.map f
  let r := L.map h ≫ inv (L.map g ≫ L.map h)
  have hl : l ≫ L.map g = 𝟙 _ := by unfold l; rw [Category.assoc, IsIso.inv_hom_id]
  have hr : L.map g ≫ r = 𝟙 _ := by unfold r; rw [← Category.assoc, IsIso.hom_inv_id]
  have e : l = r := by
    calc
      l = l ≫ (L.map g ≫ r) := by rw [hr, Category.comp_id]
      _ = r := by rw [← Category.assoc, hl, Category.id_comp]
  have hg : IsIso (L.map g) := ⟨r, hr, e ▸ hl⟩
  have hf := IsIso.of_isIso_comp_right (L.map f) (L.map g)
  have hh := IsIso.of_isIso_comp_left (L.map g) (L.map h)
  exact ⟨hf, hg, hh, inferInstance⟩
