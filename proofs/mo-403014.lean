import OMAStatements.S_mo_403014
import Mathlib

/-!
Binary biproducts compute addition and convolution gives associativity on global
elements. For interchange, insert the common unit in the middle two positions,
then in the outer two positions. The latter insertion retains the braiding.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonObj OMA.S_mo_403014 in
theorem OMA.solution : type_of% @OMA.S_mo_403014.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ _ _ X Y f g
    simp [add_comm]
  · intro C _ _ _ _ R _ f g h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · let _ : ComonObj (𝟙_ C) := ComonObj.instTensorUnit C
      simp only [globalMul, MonoidalCategory.tensorHom_def, Category.assoc]
      exact @_root_.mul_assoc (Conv (𝟙_ C) R) _ f g h
    · simp [globalMul]
    · simp [globalMul, unitors_inv_equal]
    · simp only [globalMul, MonoidalPreadditive.add_tensor, Preadditive.add_comp,
        Preadditive.comp_add]
    · simp only [globalMul, MonoidalPreadditive.tensor_add, Preadditive.add_comp,
        Preadditive.comp_add]
  · intro C _ _ _ _ _ R X Y _ f g h
    simp [MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add]
  · intro C _ _ _ X m₁ m₂ he hi
    let e := @MonObj.one _ _ _ X m₁
    let a := @MonObj.mul _ _ _ X m₁
    let b := @MonObj.mul _ _ _ X m₂
    have la : (e ⊗ₘ 𝟙 X) ≫ a = (λ_ X).hom := by
      rw [tensorHom_id]
      exact m₁.one_mul
    have ra : (𝟙 X ⊗ₘ e) ≫ a = (ρ_ X).hom := by
      rw [id_tensorHom]
      exact m₁.mul_one
    have lb : (e ⊗ₘ 𝟙 X) ≫ b = (λ_ X).hom := by
      unfold e
      rw [he, tensorHom_id]
      exact m₂.one_mul
    have rb : (𝟙 X ⊗ₘ e) ≫ b = (ρ_ X).hom := by
      unfold e
      rw [he, id_tensorHom]
      exact m₂.mul_one
    change (a ⊗ₘ a) ≫ b = tensorμ X X X X ≫ (b ⊗ₘ b) ≫ a at hi
    have hab : a = b := by
      have t := congrArg (fun k => ((𝟙 X ⊗ₘ e) ⊗ₘ (e ⊗ₘ 𝟙 X)) ≫ k) hi
      rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, ra, la, tensorμ_natural_assoc,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, rb, lb] at t
      have u : tensorμ X (𝟙_ C) (𝟙_ C) X = 𝟙 _ := by
        unfold tensorμ
        rw [braiding_tensorUnit_left]
        monoidal_coherence
      rw [u, Category.id_comp] at t
      exact (cancel_epi ((ρ_ X).hom ⊗ₘ (λ_ X).hom)).mp t.symm
    refine ⟨hab, ?_⟩
    have t := congrArg (fun k => ((e ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ e)) ≫ k) hi
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, la, ra, tensorμ_natural_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, lb, rb, ← hab] at t
    have u : tensorμ (𝟙_ C) X X (𝟙_ C) ≫ ((λ_ X).hom ⊗ₘ (ρ_ X).hom) =
        ((λ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ (β_ X X).hom := by
      unfold tensorμ
      monoidal
    rw [← Category.assoc, u, Category.assoc] at t
    exact (cancel_epi ((λ_ X).hom ⊗ₘ (ρ_ X).hom)).mp t.symm
