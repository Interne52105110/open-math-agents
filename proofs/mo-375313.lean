import OMAStatements.S_mo_375313
import Mathlib

/-!
Hilbert 90 makes the restricted coboundary map surjective. Its kernel
consists of base field units by Galois descent. Quotienting the image
by integral coboundaries adds the integral generators to this kernel.
-/

open OMA.S_mo_375313 in
theorem OMA.solution : type_of% @OMA.S_mo_375313.main := by
  intro k K _ _ _ _ _ _
  have hs : Function.Surjective (invariantDelta k K) := by
    intro f
    obtain ⟨x, hx⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
      f.val f.property.1
    have he : delta k K x = f.val := funext hx
    refine ⟨⟨x, ?_⟩, Subtype.ext he⟩
    change delta k K x ∈ unitCocycles k K
    rw [he]
    exact f.property
  have hk : (invariantDelta k K).ker = baseGenerators k K := by
    apply Subgroup.ext
    intro x
    change invariantDelta k K x = 1 ↔
      ∃ y : kˣ, Units.map (algebraMap k K).toMonoidHom y = x.val
    constructor
    · intro h
      have hf : (x.val : K) ∈ Set.range (algebraMap k K) := by
        apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
        intro σ
        have he : (σ • x.val) / x.val = 1 :=
          congrArg (fun z : unitCocycles k K => z.val σ) h
        exact congrArg Units.val (div_eq_one.mp he)
      obtain ⟨a, ha⟩ := hf
      have hn : a ≠ 0 := by
        intro hz
        rw [hz, map_zero] at ha
        exact x.val.ne_zero ha.symm
      exact ⟨Units.mk0 a hn, Units.ext ha⟩
    · rintro ⟨y, hy⟩
      apply Subtype.ext
      funext σ
      change σ • x.val / x.val = 1
      apply div_eq_one.mpr
      apply Units.ext
      change σ (x.val : K) = (x.val : K)
      rw [← hy]
      exact σ.commutes (y : k)
  let N := (integralGenerators k K).map (invariantDelta k K)
  let φ := (QuotientGroup.mk' N).comp (invariantDelta k K)
  have he : φ.ker = integralGenerators k K ⊔ baseGenerators k K := by
    unfold φ N
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', Subgroup.comap_map_eq, hk]
  unfold unitH1 relativePrincipal
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective φ
    ((QuotientGroup.mk'_surjective N).comp hs)).symm.trans
      (QuotientGroup.quotientMulEquivOfEq he)⟩
