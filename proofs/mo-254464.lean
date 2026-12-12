import OMAStatements.S_mo_254464
import Mathlib

/-!
(1) For `f : X ⟶ ⊥`, `prod.lift (𝟙 X) f` is a section of the isomorphism `prod.fst`, hence its
inverse, so `f = inv prod.fst ≫ prod.snd` is determined.
(2) If `prod.snd` is an isomorphism, `X ⨯ ⊥` is initial. For `f : X ⟶ ⊥`, the map
`initial.to X` is inverse to `f`: `f ≫ initial.to X` factors through `prod.lift (𝟙 X) f`
and `prod.snd ≫ initial.to X = prod.fst` by initiality.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_254464.main := by
  intro C _ _ _
  constructor
  · intro hA X
    have _ := hA X
    refine ⟨⟨⟨inv (prod.fst : X ⨯ ⊥_ C ⟶ X) ≫ prod.snd⟩, fun f => ?_⟩⟩
    show f = inv (prod.fst : X ⨯ ⊥_ C ⟶ X) ≫ prod.snd
    have hs : prod.lift (𝟙 X) f = inv (prod.fst : X ⨯ ⊥_ C ⟶ X) :=
      IsIso.eq_inv_of_inv_hom_id (prod.lift_fst _ _)
    rw [← hs, prod.lift_snd]
  · intro hT X f
    have _ := hT X
    have e : IsInitial (X ⨯ ⊥_ C) :=
      initialIsInitial.ofIso (asIso (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C)).symm
    refine ⟨⟨initial.to X, ?_, initial.hom_ext _ _⟩⟩
    calc f ≫ initial.to X = prod.lift (𝟙 X) f ≫ prod.snd ≫ initial.to X := by
          rw [prod.lift_snd_assoc]
      _ = prod.lift (𝟙 X) f ≫ prod.fst := by rw [e.hom_ext (prod.snd ≫ initial.to X) prod.fst]
      _ = 𝟙 X := prod.lift_fst _ _
