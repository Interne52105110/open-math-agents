import OMAStatements.S_mo_511854
import Mathlib

/-!
Projection identifies the legs of any cone, so the equalizer supplies
the pullback. Properness follows by base change. The polynomial X
distinguishes the two constant sections at every point.
-/

open OMA.S_mo_511854 AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_511854.main := by
  constructor
  · intro X E π s z hs hz
    have pb : IsPullback (zeroInclusion s z) (zeroInclusion s z) z s := by
      refine IsPullback.of_isLimit' ⟨(equalizer.condition s z).symm⟩ ?_
      apply PullbackCone.isLimitAux'
      intro c
      have e : c.fst = c.snd := by
        simpa only [Category.assoc, hz, hs, Category.comp_id] using
          congrArg (fun f => f ≫ π) c.condition
      have he : c.fst ≫ s = c.fst ≫ z := by
        rw [c.condition, e]
      refine ⟨equalizer.lift c.fst he, equalizer.lift_ι _ _, (equalizer.lift_ι _ _).trans e, ?_⟩
      intro m hm _
      exact (cancel_mono (equalizer.ι s z)).mp (hm.trans (equalizer.lift_ι _ _).symm)
    refine ⟨pb, fun h => ?_⟩
    exact MorphismProperty.of_isPullback (P := @IsProper) pb (inferInstance : IsProper z)
  have he : IsEmpty (zeroScheme (constantSection 1) (constantSection 0)) := by
    constructor
    intro x
    let y : PrimeSpectrum ℚ := zeroInclusion (constantSection 1) (constantSection 0) x
    have eq : constantSection 1 y = constantSection 0 y :=
      congrArg (fun f => f x) (equalizer.condition (constantSection 1) (constantSection 0))
    have mem : Polynomial.X ∈ (constantSection 0 y : PrimeSpectrum (Polynomial ℚ)).asIdeal := by
      change Polynomial.eval 0 Polynomial.X ∈ y.asIdeal
      simp
    rw [← eq] at mem
    change Polynomial.eval 1 Polynomial.X ∈ y.asIdeal at mem
    rw [Polynomial.eval_X] at mem
    exact y.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr mem)
  refine ⟨?_, he, ?_⟩
  · intro a
    unfold constantSection lineProjection point line
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change Polynomial.eval a (Polynomial.C x) = x
    rw [Polynomial.eval_C]
  · intro A _ flatPull push
    rintro ⟨β, hβ⟩
    rw [Subsingleton.elim β 0, map_zero, flatPull.symm_apply_apply] at hβ
    exact zero_ne_one hβ
