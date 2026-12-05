import OMAStatements.S_mo_247808
import Mathlib

/-!
Everything is checked on the hom components of the isomorphisms: the hypothesis on `γ` gives
`R.map γ.hom` and `R.map γ.inv` in terms of `iₐ`, `iₓ`, and the two directions of the
equivalence use `k := γ.symm ≪≫ δ` and `δ := γ ≪≫ k`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_247808.main := by
  intro C D _ _ Fₐ Fₓ R B iₐ iₓ s hs γ hγ
  have hγh : R.map γ.hom = iₐ.hom ≫ iₓ.inv := congrArg Iso.hom hγ
  have hγi : R.map γ.inv = iₓ.hom ≫ iₐ.inv := congrArg Iso.inv hγ
  refine ⟨fun g => ?_, fun t => ⟨?_, ?_⟩⟩
  · have key : iₐ.inv ≫ R.map (s g).hom ≫ iₐ.hom = g.hom := congrArg Iso.hom (hs g)
    ext
    show iₓ.inv ≫ R.map (γ.inv ≫ (s g).hom ≫ γ.hom) ≫ iₓ.hom = g.hom
    simp [hγh, hγi, key]
  · rintro ⟨δ, hδ, ht⟩
    have hδh : R.map δ.hom = iₐ.hom ≫ iₓ.inv := congrArg Iso.hom hδ
    refine ⟨(γ.symm ≪≫ δ : Fₓ ≅ Fₓ), ?_, fun g => ?_⟩
    · ext
      simp [hγi, hδh]
    · rw [ht g]
      ext
      show δ.inv ≫ (s g).hom ≫ δ.hom =
        (δ.inv ≫ γ.hom) ≫ (γ.inv ≫ (s g).hom ≫ γ.hom) ≫ (γ.inv ≫ δ.hom)
      simp
  · rintro ⟨k, hk, ht⟩
    have hkh : R.map k.hom = 𝟙 _ := congrArg Iso.hom hk
    refine ⟨γ ≪≫ k, ?_, fun g => ?_⟩
    · ext
      show R.map (γ.hom ≫ k.hom) = iₐ.hom ≫ iₓ.inv
      simp [hγh, hkh]
    · rw [ht g]
      ext
      show k.inv ≫ (γ.inv ≫ (s g).hom ≫ γ.hom) ≫ k.hom =
        (k.inv ≫ γ.inv) ≫ (s g).hom ≫ γ.hom ≫ k.hom
      simp
