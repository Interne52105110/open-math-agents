import OMAStatements.S_mo_293739
import Mathlib

/-!
Lift the projection to the complex plane. Within a covering chart the lift
has open image because the projection is open. Its compact image would
then be a nonempty clopen subset of the noncompact connected plane.
-/

theorem OMA.solution : type_of% @OMA.S_mo_293739.main := by
  intro Λ Y D _ _ _ _ _ _ hΛ f hop hsur
  let p : ℂ → ℂ ⧸ Λ := QuotientAddGroup.mk
  have hc : IsCoveringMap p := (Λ.isAddQuotientCoveringMap hΛ).isCoveringMap
  let g : C(Y, ℂ ⧸ Λ) := ⟨Prod.fst ∘ f, continuous_fst.comp f.continuous⟩
  obtain ⟨d⟩ := ‹Nonempty D›
  obtain ⟨y, hy⟩ := hsur (p 0, d)
  have he : p 0 = g y := (congrArg Prod.fst hy).symm
  obtain ⟨G, ⟨_, hG⟩, _⟩ := hc.existsUnique_continuousMap_lifts g y 0 he
  have ho : IsOpenMap (p ∘ G) := hG.symm ▸ (show IsOpenMap g from hop hsur)
  have hopen : IsOpen (Set.range G) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨e, ha, hp⟩ := hc.isLocalHomeomorph (G a)
    refine ⟨e.source ∩ p ⁻¹' ((p ∘ G) '' (G ⁻¹' e.source)), ?_,
      e.open_source.inter ((ho _ (e.open_source.preimage G.continuous)).preimage hc.continuous),
      ha, a, ha, rfl⟩
    rintro z ⟨hz, b, hb, h⟩
    refine ⟨b, e.injOn hb hz ?_⟩
    rw [← hp]
    exact h
  have hk := isCompact_range G.continuous
  exact hk.ne_univ (IsClopen.eq_univ ⟨hk.isClosed, hopen⟩ ⟨G y, y, rfl⟩)
