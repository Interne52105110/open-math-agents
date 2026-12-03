import OMAStatements.S_mo_239261
import Mathlib

/-!
Since the map is a submersion at every point, the regular principal values are exactly the
principal locus, so the set in question is the preimage of an open dense set. It is open by
continuity, and dense because a submersion is an open map: in charts it is a linear projection,
which is open, and the extended charts are local homeomorphisms onto open sets (no boundary).
-/

open scoped Topology ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_239261.main := by
  intro E F HM HW M W _ _ _ _ _ _ _ _ _ _ G _ _ _ _ _ _ _ _ _ I J _ _ _ _ Φ H _ _ hSub hOpen hDense
  have hat : ∀ x, Manifold.IsSubmersionAt I J ∞ Φ x := fun x => hSub.isSubmersionAt x
  have heq : Φ ⁻¹' OMA.S_mo_239261.regularPrincipalValues I J Φ H
      = Φ ⁻¹' OMA.S_mo_239261.principalLocus H := by
    ext x
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨fun x' _ => hat x', h⟩
  rw [heq]
  have hcont : Continuous Φ := hSub.contMDiff.continuous
  have hopenmap : IsOpenMap Φ := by
    rw [isOpenMap_iff_nhds_le]
    intro x t ht
    rw [Filter.mem_map] at ht
    let s := Φ ⁻¹' t
    have hs : s ∈ 𝓝 x := ht
    let h := hat x
    let φ := h.domChart
    let ψ := h.codChart
    have hs' : s ∩ φ.source ∈ 𝓝 x :=
      Filter.inter_mem hs (φ.open_source.mem_nhds h.mem_domChart_source)
    have hA : (φ.extend I) '' (s ∩ φ.source) ∈ 𝓝 ((φ.extend I) x) :=
      φ.extend_image_nhds_mem_nhds_of_boundaryless h.mem_domChart_source hs'
    have hom : IsOpenMap (Prod.fst ∘ h.equiv) :=
      isOpenMap_fst.comp h.equiv.toHomeomorph.isOpenMap
    have hB : (Prod.fst ∘ h.equiv) '' ((φ.extend I) '' (s ∩ φ.source))
        ∈ 𝓝 ((Prod.fst ∘ h.equiv) ((φ.extend I) x)) := hom.image_mem_nhds hA
    have key : ∀ y ∈ φ.source,
        (Prod.fst ∘ h.equiv) ((φ.extend I) y) = (ψ.extend J) (Φ y) := by
      intro y hy
      have hy' : (φ.extend I) y ∈ (φ.extend I).target :=
        (φ.extend I).map_source (by rwa [φ.extend_source])
      have := h.writtenInCharts hy'
      simp only [Function.comp_apply] at this ⊢
      rw [← this, φ.extend_left_inv hy]
    rw [key x h.mem_domChart_source] at hB
    have hN : ψ.source ∩ (ψ.extend J) ⁻¹'
        ((Prod.fst ∘ h.equiv) '' ((φ.extend I) '' (s ∩ φ.source))) ∈ 𝓝 (Φ x) :=
      Filter.inter_mem (ψ.open_source.mem_nhds h.mem_codChart_source)
        ((ψ.continuousAt_extend h.mem_codChart_source).preimage_mem_nhds hB)
    refine Filter.mem_of_superset hN ?_
    rintro w ⟨hw1, hw2⟩
    obtain ⟨_, ⟨y, ⟨hys, hyφ⟩, rfl⟩, hz⟩ := hw2
    rw [key y hyφ] at hz
    have h1 := ψ.extend_left_inv (I := J) hw1
    have h2 := ψ.extend_left_inv (I := J) (h.source_subset_preimage_source hyφ)
    have hwy : w = Φ y := by rw [← h1, ← h2, hz]
    rw [hwy]
    exact hys
  exact ⟨hOpen.preimage hcont, hDense.preimage hopenmap⟩
