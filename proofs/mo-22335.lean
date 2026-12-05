import OMAStatements.S_mo_22335
import Mathlib

/-!
Counterexample: π = Spec ℂ ⟶ Spec ℝ (faithfully flat, so flat and surjective), Z = Spec ℂ and
f = 𝟙. The fibre condition holds since Spec ℂ has a single point. But there is no morphism
Spec ℝ ⟶ Spec ℂ at all: on global sections it would give a ring map ℂ → ℝ, sending i to a real
square root of -1.
-/

open AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22335.main) := by
  intro H
  have hnohom : IsEmpty (Spec (CommRingCat.of ℝ) ⟶ Spec (CommRingCat.of ℂ)) := by
    refine ⟨fun g => ?_⟩
    let ψ : ℂ →+* ℝ := ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ g.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom).hom
    have h : ψ Complex.I * ψ Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    nlinarith [sq_nonneg (ψ Complex.I)]
  have hfs : Flat (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
    rw [flat_and_surjective_SpecMap_iff, CommRingCat.hom_ofHom,
      RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance
  obtain ⟨g, -⟩ := H _ _ _ hfs.1 hfs.2 _ (𝟙 _) (fun x x' _ => by rw [Subsingleton.elim x x'])
  exact hnohom.false g
