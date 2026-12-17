import OMAStatements.S_mo_153531
import Mathlib

/-!
Test reflection on residue fields and use stability of surjectivity
under base change. Reduction of the integers modulo four identifies
the two polynomial evaluations at zero and two.
-/

open OMA.S_mo_153531 AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_153531.main := by
  constructor
  · intro X Y f
    unfold ReflectsInitialPullbacks
    simp_rw [isInitial_iff_isEmpty]
    constructor
    · intro hf Z g h
      exact ⟨fun z => by
        obtain ⟨t,_⟩ := (pullback.snd f g).surjective z
        exact h.false t⟩
    · intro h
      constructor
      intro y
      by_contra hn
      let g := Y.fromSpecResidueField y
      have empty : IsEmpty (pullback f g : Scheme) := by
        refine ⟨fun t => hn ⟨pullback.fst f g t, ?_⟩⟩
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
        exact Y.fromSpecResidueField_apply _ _
      exact (h _ g empty).false (Classical.arbitrary _)
  · let I := nilradical (ZMod 4)
    let q := Ideal.Quotient.mk I
    let π := CommRingCat.ofHom q
    refine ⟨_, _, Spec.map π, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, (IsFinite.SpecMap_iff π).mpr
        (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective), ?_, ?_⟩
    · constructor
      change Function.Surjective (PrimeSpectrum.comap q)
      intro p
      change p ∈ Set.range (PrimeSpectrum.comap q)
      rw [range_comap_of_surjective _ q Ideal.Quotient.mk_surjective]
      change RingHom.ker (Ideal.Quotient.mk I) ≤ p.asIdeal
      rw [Ideal.mk_ker]
      exact nilradical_le_prime _
    · intro h
      have hz : q 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (show IsNilpotent (2 : ZMod 4) from ⟨2, by decide⟩)
      let e := fun a : ZMod 4 => CommRingCat.ofHom (Polynomial.evalRingHom a)
      have same : e 2 ≫ π = e 0 ≫ π := by
        apply CommRingCat.hom_ext
        apply Polynomial.ringHom_ext
        · intro a
          change q (Polynomial.eval 2 (Polynomial.C a)) = q (Polynomial.eval 0 (Polynomial.C a))
          rw [Polynomial.eval_C, Polynomial.eval_C]
        · change q (Polynomial.eval 2 Polynomial.X) = q (Polynomial.eval 0 Polynomial.X)
          rw [Polynomial.eval_X, Polynomial.eval_X, hz, map_zero]
      have he : e 2 = e 0 := by
        apply Spec.map_injective
        rw [← cancel_epi (Spec.map π), ← Spec.map_comp, ← Spec.map_comp, same]
      have bad := ConcreteCategory.congr_hom he Polynomial.X
      change Polynomial.eval (2 : ZMod 4) Polynomial.X = Polynomial.eval 0 Polynomial.X at bad
      rw [Polynomial.eval_X, Polynomial.eval_X] at bad
      exact (by decide : (2 : ZMod 4) ≠ 0) bad
