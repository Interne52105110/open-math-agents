import OMAStatements.S_mo_319153
import Mathlib

/-!
The statement is false. Let `B = (-∞, 0] ⊔ [0, ∞)` and `π : B → ℝ` the closed surjective
map gluing the two copies of `0`. It is a quotient map, hence an effective epimorphism of `TopCat`,
so it is the coequalizer of its kernel pair, a reflexive pair. If `toSSet` preserved this colimit,
evaluating at `⦋1⦌` would give a colimit in `Type`, so every singular 1-simplex of `ℝ` would lift
through `π` (or through the kernel pair). But the 1-simplex `x ↦ 2 x₀ - 1` takes the values `1`
and `-1`, while its lift has connected domain and so lands in one summand of `B`.
-/

open CategoryTheory CategoryTheory.Limits Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319153.main) := by
  intro h
  let B : TopCat.{0} := TopCat.of ((Set.Iic (0 : ℝ)) ⊕ (Set.Ici (0 : ℝ)))
  let Q : TopCat.{0} := TopCat.of ℝ
  let π : B ⟶ Q := TopCat.ofHom ⟨Sum.elim Subtype.val Subtype.val,
    continuous_subtype_val.sumElim continuous_subtype_val⟩
  have hq : IsQuotientMap π := by
    refine IsClosedMap.isQuotientMap ?_ π.hom.continuous ?_
    · exact IsClosedMap.sumElim isClosed_Iic.isClosedMap_subtype_val
        isClosed_Ici.isClosedMap_subtype_val
    · intro x
      rcases le_total x 0 with hx | hx
      · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  have : EffectiveEpi π := (TopCat.effectiveEpi_iff_isQuotientMap π).mpr hq
  let c := PullbackCone.mk (pullback.fst π π) (pullback.snd π π) pullback.condition
  have hc := isColimitCoforkOfEffectiveEpi π c (pullbackIsPullback π π)
  have hrefl : IsReflexivePair c.fst c.snd :=
    IsReflexivePair.mk' (pullback.lift (𝟙 B) (𝟙 B) rfl) (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
  have hp : PreservesColimit (parallelPair c.fst c.snd) TopCat.toSSet := h _ _ c.fst c.snd hrefl
  have hc' := isColimitOfPreserves TopCat.toSSet hc
  have hT := isColimitOfPreserves
    ((evaluation SimplexCategoryᵒᵖ (Type)).obj (Opposite.op (SimplexCategory.mk 1))) hc'
  let γ : C(stdSimplex ℝ (Fin 2), ℝ) := ⟨fun x => 2 * x.1 0 - 1,
    (continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).sub
      continuous_const⟩
  have finish : ∀ ℓ : C(stdSimplex ℝ (Fin 2), (Set.Iic (0 : ℝ)) ⊕ (Set.Ici (0 : ℝ))),
      (∀ z, γ z = π (ℓ z)) → False := by
    intro ℓ key
    have h1 : ∀ z, ℓ z ∈ Set.range Sum.inl → γ z ≤ 0 := by
      rintro z ⟨a, ha⟩
      rw [key z, ← ha]
      exact a.2
    have h2 : ∀ z, ℓ z ∉ Set.range Sum.inl → 0 ≤ γ z := by
      intro z hz
      rcases hl : ℓ z with a | b
      · exact absurd ⟨a, hl.symm⟩ hz
      · rw [key z, hl]
        exact b.2
    let z0 : stdSimplex ℝ (Fin 2) := ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩
    let z1 : stdSimplex ℝ (Fin 2) := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
    have hz0 : γ z0 = -1 := by
      simp [γ, z0]
    have hz1 : γ z1 = 1 := by
      norm_num [γ, z1]
    rcases isClopen_iff.mp (isClopen_range_inl.preimage ℓ.continuous) with hU | hU
    · have hn : z0 ∉ ℓ ⁻¹' Set.range Sum.inl := by
        rw [hU]
        exact Set.notMem_empty z0
      have := h2 z0 hn
      linarith
    · have hn : z1 ∈ ℓ ⁻¹' Set.range Sum.inl := by
        rw [hU]
        exact Set.mem_univ z1
      have := h1 z1 hn
      linarith
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hT
    ((TopCat.toSSetObjEquiv Q (Opposite.op (SimplexCategory.mk 1))).symm γ)
  have hy' := congrArg (TopCat.toSSetObjEquiv Q (Opposite.op (SimplexCategory.mk 1))) hy
  rw [Equiv.apply_symm_apply] at hy'
  rcases j with _ | _
  · refine finish ((c.fst.hom).comp
      (TopCat.toSSetObjEquiv c.pt (Opposite.op (SimplexCategory.mk 1)) y)) fun z => ?_
    rw [← hy']
    rfl
  · refine finish (TopCat.toSSetObjEquiv B (Opposite.op (SimplexCategory.mk 1)) y) fun z => ?_
    rw [← hy']
    rfl
