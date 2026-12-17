import OMAStatements.S_mo_294113
import Mathlib

/-!
Transport regularity along the projective stalk isomorphism and apply
the cotangent dimension criterion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_294113.main := by
  intro A σ _ _ _ 𝒜 _ x
  let e := AlgebraicGeometry.Proj.stalkIso' 𝒜 x
  constructor
  · intro h
    have := IsRegularLocalRing.of_ringEquiv e
    exact ⟨inferInstance, (IsRegularLocalRing.iff_finrank_cotangentSpace _).mp this⟩
  · rintro ⟨hn, he⟩
    have := (IsRegularLocalRing.iff_finrank_cotangentSpace
      (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal)).mpr he
    exact IsRegularLocalRing.of_ringEquiv e.symm
