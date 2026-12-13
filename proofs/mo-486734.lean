import OMAStatements.S_mo_486734
import Mathlib

/-!
Expand the tensorator and use associator naturality.
At the tensor unit the triangle identity identifies the two insertions of a unit.
-/

open CategoryTheory MonoidalCategory OMA.S_mo_486734 in
theorem OMA.solution : type_of% @OMA.S_mo_486734.main := by
  intro C _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y X' Y' f g h k
    unfold tensorator
    rw [Category.assoc, tensorHom_comp_tensorHom]
  · intro X Y Z f g h
    unfold tensorator
    have e : (((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) ⊗ₘ h) =
        ((λ_ (𝟙_ C)).inv ▷ (𝟙_ C)) ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [e, Category.assoc, Category.assoc, associator_naturality, ← Category.assoc
      ((λ_ (𝟙_ C)).inv ▷ (𝟙_ C)), unitors_inv_equal, triangle_assoc_comp_right_inv,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ← unitors_inv_equal]
  · intro X f
    unfold tensorator
    rw [Category.assoc, id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  · intro X f
    unfold tensorator
    rw [Category.assoc, tensorHom_id, rightUnitor_naturality, unitors_inv_equal,
      Iso.inv_hom_id_assoc]
