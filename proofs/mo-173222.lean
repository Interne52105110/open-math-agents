import OMAStatements.S_mo_173222
import Mathlib

/-!
The adjunction bijections `(F.obj B ⟶ X) ≃ (B ⟶ L.obj X)` are natural in `B`, so precomposition with
`F.map s` corresponds to precomposition with `s`. Hence one is bijective iff the other is, and both
sides of the equivalence say the same thing.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_173222.main := by
  intro C _ R S L F η _ _ adj
  have key : ∀ ⦃A B : C⦄ (s : A ⟶ B) (X : C),
      Function.Bijective (fun g : F.obj B ⟶ X => F.map s ≫ g) ↔
        Function.Bijective (fun h : B ⟶ L.obj X => s ≫ h) := by
    intro A B s X
    have hfun : (fun g : F.obj B ⟶ X => F.map s ≫ g) =
        (adj.homEquiv A X).symm ∘ (fun h : B ⟶ L.obj X => s ≫ h) ∘ (adj.homEquiv B X) := by
      funext g
      show _ = (adj.homEquiv A X).symm (s ≫ adj.homEquiv B X g)
      rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    rw [hfun, Equiv.comp_bijective, Equiv.bijective_comp]
  constructor
  · intro hL A B s hs X hX
    exact (key s X).mpr (hL X hX s hs)
  · intro h X hX A B s hs
    exact (key s X).mp (h s hs X hX)
