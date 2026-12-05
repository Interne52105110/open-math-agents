import OMAStatements.S_mo_379974
import Mathlib

/-!
Tensor product descends to isomorphism classes (it respects isomorphisms), and the associator
and unitors give the monoid axioms. Equality of classes is isomorphism of objects, units of the
monoid are the tensor-invertible objects, so irreducibility translates directly.
-/

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_379974.main := by
  intro C _ _
  let m : Monoid (OMA.S_mo_379974.Classes C) :=
    { mul := Quotient.map₂ (fun X Y : C => X ⊗ Y) (fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨e ⊗ᵢ f⟩)
      one := OMA.S_mo_379974.cls (𝟙_ C)
      mul_assoc := by rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩; exact Quotient.sound ⟨α_ X Y Z⟩
      one_mul := by rintro ⟨X⟩; exact Quotient.sound ⟨λ_ X⟩
      mul_one := by rintro ⟨X⟩; exact Quotient.sound ⟨ρ_ X⟩ }
  have hE : ∀ P Q : C, OMA.S_mo_379974.cls P = OMA.S_mo_379974.cls Q ↔ Nonempty (P ≅ Q) :=
    fun _ _ => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  have hU : ∀ P : C, IsUnit (OMA.S_mo_379974.cls P) ↔ OMA.S_mo_379974.TensorUnitLike P := by
    intro P
    rw [isUnit_iff_exists]
    constructor
    · rintro ⟨b, h1, h2⟩
      obtain ⟨Y, rfl⟩ := Quotient.exists_rep b
      exact ⟨Y, (hE (P ⊗ Y) (𝟙_ C)).1 h1, (hE (Y ⊗ P) (𝟙_ C)).1 h2⟩
    · rintro ⟨Y, h1, h2⟩
      exact ⟨OMA.S_mo_379974.cls Y, (hE (P ⊗ Y) (𝟙_ C)).2 h1, (hE (Y ⊗ P) (𝟙_ C)).2 h2⟩
  refine ⟨m, rfl, fun A B => rfl, fun X => ?_⟩
  unfold OMA.S_mo_379974.TensorIrreducible
  rw [irreducible_iff, hU]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a b hab => ?_⟩
    obtain ⟨A, rfl⟩ := Quotient.exists_rep a
    obtain ⟨B, rfl⟩ := Quotient.exists_rep b
    exact (h2 A B ((hE X (A ⊗ B)).1 hab)).imp (hU A).2 (hU B).2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun A B h => ?_⟩
    exact (h2 (a := OMA.S_mo_379974.cls A) (b := OMA.S_mo_379974.cls B)
      ((hE X (A ⊗ B)).2 h)).imp (hU A).1 (hU B).1
