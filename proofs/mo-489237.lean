import OMAStatements.S_mo_489237
import Mathlib

/-!
Cover the spectrum of integers modulo four by its reduction. An étale
neighborhood induces an injective map on stalks by faithful flatness.
Factorization through the reduction would therefore force every stalk
of the original scheme to be reduced.
-/

open AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489237.main) := by
  intro h
  have inj {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (f : A →+* B) [IsLocalHom f] (hf : f.Flat) : Function.Injective f := by
    let _ := f.toAlgebra
    have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp hf
    have : IsLocalHom (algebraMap A B) := ‹IsLocalHom f›
    have ff : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact (RingHom.faithfullyFlat_algebraMap_iff.mpr ff).injective
  have red (X Z : Scheme.{0}) (hz : AlgebraicGeometry.IsReduced Z) (i : Z ⟶ X)
      (hi : IsClosedImmersion i) (hs : Function.Surjective i) :
      AlgebraicGeometry.IsReduced X := by
    have hr (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
      obtain ⟨_, V, g, v, he, rfl, _⟩ :=
        h X 1 (fun _ => Z) (fun _ => i) (fun _ => hi) (fun y => ⟨0, hs y⟩) x
      have hin := inj ((g ≫ i).stalkMap v).hom (Flat.stalkMap (g ≫ i) v)
      rw [Scheme.Hom.stalkMap_comp] at hin
      apply isReduced_of_injective (i.stalkMap (g v)).hom
      intro a b hab
      apply hin
      exact congrArg (g.stalkMap v).hom hab
    exact isReduced_of_isReduced_stalk X
  let R := CommRingCat.of (ZMod 4)
  let I := nilradical R
  have hq : _root_.IsReduced (R ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_isRadical ⊥)
  have hs : Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
    rw [← Set.range_eq_univ, range_comap_of_surjective _ _
      Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact PrimeSpectrum.zeroLocus_nilradical
  have hr : _root_.IsReduced (ZMod 4) := (affine_isReduced_iff R).mp
    (red (Spec R) (Spec (CommRingCat.of (R ⧸ I)))
      ((affine_isReduced_iff (CommRingCat.of (R ⧸ I))).mpr hq)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      (IsClosedImmersion.spec_of_quotient_mk (R := R) I) hs)
  exact (by decide : (2 : ZMod 4) ≠ 0) (IsNilpotent.eq_zero ⟨2, by decide⟩)
