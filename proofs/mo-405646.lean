import OMAStatements.S_mo_405646
import Mathlib

/-!
In a braided category an exact pairing of `X` and `D` gives one of `D` and `X`, with coevaluation
`η ≫ β⁻¹` and evaluation `β ≫ ε`; in a symmetric category `(β_ D X).inv = (β_ X D).hom`, so these
are the required maps. For the last part, naturality of the braiding rewrites both sides of the
second equation as `(β_ X E).hom` followed by the two sides of the first equation, and
`(β_ X E).hom` is an isomorphism, hence can be cancelled.
-/

open CategoryTheory MonoidalCategory BraidedCategory in
theorem OMA.solution : type_of% @OMA.S_mo_405646.main := by
  intro C _ _ _ X D Y E _ _
  refine ⟨exactPairing_swap X D, exactPairing_swap Y E, ?_, rfl, ?_, rfl, ?_⟩
  · show η_ X D ≫ (β_ D X).inv = η_ X D ≫ (β_ X D).hom
    rw [SymmetricCategory.braiding_swap_eq_inv_braiding D X]
  · show η_ Y E ≫ (β_ E Y).inv = η_ Y E ≫ (β_ Y E).hom
    rw [SymmetricCategory.braiding_swap_eq_inv_braiding E Y]
  · intro f g
    show _ ↔ (𝟙 X ⊗ₘ g) ≫ (β_ X D).hom ≫ ε_ X D = (f ⊗ₘ 𝟙 E) ≫ (β_ Y E).hom ≫ ε_ Y E
    rw [← Category.assoc, ← Category.assoc, braiding_naturality, braiding_naturality,
      Category.assoc, Category.assoc, cancel_epi]
