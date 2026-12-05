import OMAStatements.S_mo_421089
import Mathlib

/-!
Part 1: L preserves the pullback square, and in a pullback square whose opposite side is an
isomorphism, the first projection is an isomorphism.
Part 2: through the adjunction bijection, precomposition with f on maps into R d corresponds to
precomposition with the isomorphism L f, hence is bijective; this transfers along isomorphisms.
Conversely the unit at T becomes an isomorphism after L, so it has a retraction r, and injectivity
for maps into R (L T) shows that r is also a section, so T is isomorphic to R (L T).
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_421089.main := by
  intro C D _ _ _ _ L R a _ _ _
  have key : ∀ d : D, ∀ {X Y : C} (f : X ⟶ Y), IsIso (L.map f) →
      Function.Bijective (fun h : Y ⟶ R.obj d => f ≫ h) := by
    intro d X Y f hf
    constructor
    · intro h h' e
      have e' : f ≫ h = f ≫ h' := e
      have := congrArg (a.homEquiv X d).symm e'
      rw [a.homEquiv_naturality_left_symm, a.homEquiv_naturality_left_symm, cancel_epi] at this
      exact (a.homEquiv Y d).symm.injective this
    · intro k
      refine ⟨a.homEquiv Y d (inv (L.map f) ≫ (a.homEquiv X d).symm k), ?_⟩
      show f ≫ _ = k
      rw [← a.homEquiv_naturality_left, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · intro P X Y Z p q f g hsq hg
    exact (hsq.map L).isIso_fst_of_isIso hg
  · intro T
    constructor
    · rintro ⟨d, ⟨i⟩⟩ X Y f hf
      obtain ⟨hi, hs⟩ := key d f hf
      constructor
      · intro h h' e
        have e' : f ≫ h = f ≫ h' := e
        have : h ≫ i.inv = h' ≫ i.inv :=
          hi (show f ≫ (h ≫ i.inv) = f ≫ (h' ≫ i.inv) by
            rw [← Category.assoc, e', Category.assoc])
        exact (cancel_mono i.inv).1 this
      · intro k
        obtain ⟨h, hh⟩ := hs (k ≫ i.inv)
        refine ⟨h ≫ i.hom, ?_⟩
        have hh' : f ≫ h = k ≫ i.inv := hh
        show f ≫ h ≫ i.hom = k
        rw [← Category.assoc, hh', Category.assoc, i.inv_hom_id, Category.comp_id]
    · intro H
      let η : T ⟶ R.obj (L.obj T) := a.unit.app T
      have hη : IsIso (L.map η) := by
        have h1 : L.map η ≫ a.counit.app (L.obj T) = 𝟙 _ := a.left_triangle_components T
        have : IsIso (L.map η ≫ a.counit.app (L.obj T)) := by
          rw [h1]
          infer_instance
        exact IsIso.of_isIso_comp_right _ (a.counit.app (L.obj T))
      obtain ⟨_, hs⟩ := H η hη
      obtain ⟨r, hr⟩ := hs (𝟙 T)
      have hr' : η ≫ r = 𝟙 T := hr
      have h2 : r ≫ η = 𝟙 _ := (key (L.obj T) η hη).1
        (show η ≫ (r ≫ η) = η ≫ 𝟙 _ by
          rw [← Category.assoc, hr', Category.id_comp, Category.comp_id])
      exact Functor.essImage.ofIso (Iso.mk η r hr' h2).symm (R.obj_mem_essImage (L.obj T))
