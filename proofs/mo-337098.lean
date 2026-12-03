import OMAStatements.S_mo_337098
import Mathlib

/-!
With a left calculus of fractions every morphism `L.obj X ⟶ L.obj Y` is a fraction
`L.map f ≫ inv (L.map s)` with `s` in `W`. For an isomorphism this makes `L.map f` an
isomorphism, hence `f` is in `W` by saturation. Conversely the images of two arrows of `W` are
isomorphisms, and they compose to an isomorphism. The right-handed case is the same with right
fractions.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_337098.main := by
  intro C D _ _ L W _ hsat X Y
  have hinv : W.IsInvertedBy L := Localization.inverts L W
  constructor
  · intro _
    constructor
    · rintro ⟨e⟩
      obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L W e.hom
      have hs : IsIso (L.map φ.s) := hinv _ φ.hs
      have h2 : L.map φ.f = e.hom ≫ L.map φ.s := by
        rw [hφ, MorphismProperty.LeftFraction.map_comp_map_s]
      refine ⟨φ.Y', φ.f, φ.s, hsat _ ?_, φ.hs⟩
      rw [h2]
      infer_instance
    · rintro ⟨Z, f, g, hf, hg⟩
      have h1 : IsIso (L.map f) := hinv _ hf
      have h2 : IsIso (L.map g) := hinv _ hg
      exact ⟨asIso (L.map f) ≪≫ (asIso (L.map g)).symm⟩
  · intro _
    constructor
    · rintro ⟨e⟩
      obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction L W e.hom
      have hs : IsIso (L.map φ.s) := hinv _ φ.hs
      have h2 : L.map φ.f = L.map φ.s ≫ e.hom := by
        rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
      refine ⟨φ.X', φ.s, φ.f, φ.hs, hsat _ ?_⟩
      rw [h2]
      infer_instance
    · rintro ⟨Z, f, g, hf, hg⟩
      have h1 : IsIso (L.map f) := hinv _ hf
      have h2 : IsIso (L.map g) := hinv _ hg
      exact ⟨(asIso (L.map f)).symm ≪≫ asIso (L.map g)⟩
