import OMAStatements.S_mo_268135
import Mathlib

/-!
The stalk map factors as the pullback stalk isomorphism followed by the
sheafification stalk isomorphism. For closed subsets the base map is a
homeomorphism. Transport the slice morphisms across these isomorphisms.
-/

open CategoryTheory TopologicalSpace TopCat AlgebraicGeometry OMA.S_mo_268135 in
theorem OMA.solution : type_of% @OMA.S_mo_268135.main := by
  have st (X : Scheme) (S : Set X) (x : TopCat.of S) :
      IsIso ((inclusionData X S).stalkMap x) := by
    let f := subsetToHull X S
    let F := (hull X S).presheaf
    let G := (Presheaf.pullback CommRingCat f).obj F
    let t := CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of S)) G
    have ht : IsIso ((Presheaf.stalkFunctor CommRingCat x).map t) :=
      Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat G
    have e : (inclusionData X S).stalkMap x =
        (Presheaf.stalkPullbackIso CommRingCat f F x).hom ≫
          (Presheaf.stalkFunctor CommRingCat x).map t := by
      refine Presheaf.stalk_hom_ext F fun U hu => ?_
      erw [PresheafedSpace.stalkMap_germ (inclusionData X S) U x hu,
        Presheaf.germ_stalkPullbackHom_assoc CommRingCat f F x U hu,
        Presheaf.stalkFunctor_map_germ]
      exact Category.assoc _ _ _
    rw [e]
    exact ((Presheaf.stalkPullbackIso CommRingCat f F x).trans
      (@asIso _ _ _ _ _ ht)).isIso_hom
  have loc (X : Scheme) (S : Set X) : Locality X S := by
    constructor
    · intro x
      have := st X S x
      let e := (asIso ((inclusionData X S).stalkMap x)).commRingCatIsoToRingEquiv
      have : IsLocalRing ((hull X S).presheaf.stalk (subsetToHull X S x)) :=
        (hull X S).toLocallyRingedSpace.isLocalRing _
      have : Nontrivial ((subspaceRinged X S).presheaf.stalk x) :=
        e.injective.nontrivial
      exact IsLocalRing.of_surjective' e.toRingHom e.surjective
    · intro x
      have := st X S x
      exact isLocalHom_of_isIso _
  have closed (X : Scheme) (S : Set X) (hs : IsClosed S) :
      IsIso (loc X S).inclusion := by
    let i := (loc X S).inclusion
    have eq : ((hullIdeal X S).support : Set X) = S := by
      rw [hullIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hs.closure_eq
    have home : IsHomeomorph i.base := by
      let back : (hull X S) → S := fun y => ⟨y.1, eq.le y.2⟩
      let e : S ≃ₜ (hull X S) :=
        { toFun := subsetToHull X S
          invFun := back
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (subsetToHull X S).hom.continuous
          continuous_invFun := continuous_subtype_val.subtype_mk _ }
      exact e.isHomeomorph
    have : Epi i.base := (TopCat.epi_iff_surjective _).mpr home.surjective
    have : LocallyRingedSpace.IsOpenImmersion i :=
      LocallyRingedSpace.IsOpenImmersion.of_stalk_iso i home.isOpenEmbedding
        (stalk_iso := st X S)
    exact LocallyRingedSpace.IsOpenImmersion.to_iso i
  refine ⟨loc, closed, ?_⟩
  intro B X Y p q S T hs ht
  let F := Over.post (X := B) Scheme.forgetToLocallyRingedSpace
  let a : (loc X S).over p ≅ F.obj (hullOver p S) :=
    Over.isoMk (@asIso _ _ _ _ _ (closed X S hs)) rfl
  let b : (loc Y T).over q ≅ F.obj (hullOver q T) :=
    Over.isoMk (@asIso _ _ _ _ _ (closed Y T ht)) rfl
  exact ⟨(Iso.homCongr a b).trans (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.symm⟩
