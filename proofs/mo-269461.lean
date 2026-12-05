import OMAStatements.S_mo_269461
import Mathlib

/-!
A quasi-compact scheme has a finite affine open cover, and the disjoint union of the members of
the cover is an affine scheme mapping onto `X`. This is the Mathlib lemma
`Scheme.exists_hom_isAffine_of_isZariskiLocalAtSource` (applied to the property of being a local
isomorphism, which plays no role here); the map to the base is the composite.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_269461.main := by
  intro k _ X _ p
  obtain ⟨Y, f, hf, -, hY⟩ :=
    @AlgebraicGeometry.Scheme.exists_hom_isAffine_of_isZariskiLocalAtSource
      @AlgebraicGeometry.IsLocalIso X inferInstance inferInstance
      (inferInstance : CategoryTheory.MorphismProperty.IsMultiplicative
        @AlgebraicGeometry.IsLocalIso).toContainsIdentities
  exact ⟨Y, hY, f ≫ p, f, rfl, hf⟩
