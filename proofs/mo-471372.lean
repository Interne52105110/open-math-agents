import OMAStatements.S_mo_471372
import Mathlib

/-!
Take F X to be the cokernel of q X, with π X the cokernel projection. The morphisms q are natural
(q X ≫ (f ⊗ f) = (f ⊗ f) ≫ q Y, by naturality of the braiding), so f ⊗ f descends to the
cokernels, which defines F on morphisms; the functor laws follow from the universal property.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_471372.main := by
  intro C _ _ _ _ _ q hq
  have nat : ∀ {X Y : C} (f : X ⟶ Y), q X ≫ (f ⊗ₘ f) = (f ⊗ₘ f) ≫ q Y := by
    intro X Y f
    simp only [q, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, BraidedCategory.braiding_naturality]
  let F : C ⥤ C :=
    { obj := fun X => cokernel (q X)
      map := fun {X Y} f => cokernel.desc (q X) ((f ⊗ₘ f) ≫ cokernel.π (q Y))
        (by rw [← Category.assoc, nat, Category.assoc, cokernel.condition, Limits.comp_zero])
      map_id := fun X => by
        apply coequalizer.hom_ext
        simp
      map_comp := fun f g => by
        apply coequalizer.hom_ext
        simp }
  exact ⟨F, fun X => cokernel.π (q X), fun X => cokernel.condition (q X),
    fun X => ⟨cokernelIsCokernel (q X)⟩, fun X Y f => (cokernel.π_desc _ _ _).symm⟩
