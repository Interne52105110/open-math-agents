import OMAStatements.S_mo_286063
import Mathlib

/-!
Finiteness and etaleness reduce to the ring map ℝ → ℂ (finite, and etale since ℂ/ℝ is a finite
separable field extension). Spec ℂ has a single point, hence is connected. A morphism
Spec ℝ ⟶ Spec ℂ would give a ring map ℂ → ℝ on global sections, sending i to a real square
root of -1, which is impossible.
-/

open AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_286063.main := by
  have hnohom : IsEmpty (Spec (CommRingCat.of ℝ) ⟶ Spec (CommRingCat.of ℂ)) := by
    refine ⟨fun g => ?_⟩
    let ψ : ℂ →+* ℝ := ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ g.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom).hom
    have h : ψ Complex.I * ψ Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    nlinarith [sq_nonneg (ψ Complex.I)]
  refine ⟨?_, ?_, ?_, hnohom⟩
  · rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance
  · rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
    exact { formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
            finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  · infer_instance
