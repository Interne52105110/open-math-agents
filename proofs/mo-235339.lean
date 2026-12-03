import OMAStatements.S_mo_235339
import Mathlib

/-!
Smoothness: the charts of `c.toChartedSpace` are the `c.openPartialHomeomorph e he`, whose
coordinate changes are those of `c`, so `isManifold_of_contDiffOn` applies.
Hausdorff: sets `e ⁻¹' U ∩ e.source` are basic open sets of the generated topology, and
conversely an open `u` near `x` gives the open `target ∩ symm ⁻¹' u` in the model space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235339.main := by
  intro M n c smooth
  have hopen : ∀ (e : PartialEquiv M (EuclideanSpace ℝ (Fin n))) (_ : e ∈ c.atlas)
      (s : Set (EuclideanSpace ℝ (Fin n))), IsOpen s →
      @IsOpen M c.toTopologicalSpace (e ⁻¹' s ∩ e.source) := fun e he s hs =>
    TopologicalSpace.GenerateOpen.basic _
      (Set.mem_iUnion.2 ⟨e, Set.mem_iUnion.2 ⟨he, Set.mem_iUnion.2 ⟨s,
        Set.mem_iUnion.2 ⟨hs, rfl⟩⟩⟩⟩)
  refine ⟨?_, ?_⟩
  · refine @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ _ _ M c.toTopologicalSpace c.toChartedSpace
      (fun e e' he he' => ?_)
    have he2 : e ∈ ⋃ (e0 : PartialEquiv M (EuclideanSpace ℝ (Fin n))) (he0 : e0 ∈ c.atlas),
        {c.openPartialHomeomorph e0 he0} := he
    have he2' : e' ∈ ⋃ (e0 : PartialEquiv M (EuclideanSpace ℝ (Fin n))) (he0 : e0 ∈ c.atlas),
        {c.openPartialHomeomorph e0 he0} := he'
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at he2 he2'
    obtain ⟨e0, he0, rfl⟩ := he2
    obtain ⟨f0, hf0, rfl⟩ := he2'
    simp
    exact smooth e0 f0 he0 hf0
  · constructor
    · let _ : TopologicalSpace M := c.toTopologicalSpace
      intro hT x y hxy
      obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := @t2_separation M c.toTopologicalSpace hT _ _ hxy
      have hU : IsOpen ((c.chartAt x).target ∩ (c.chartAt x).symm ⁻¹' u) :=
        (c.openPartialHomeomorph (c.chartAt x) (c.chart_mem_atlas x)).isOpen_inter_preimage_symm hu
      have hV : IsOpen ((c.chartAt y).target ∩ (c.chartAt y).symm ⁻¹' v) :=
        (c.openPartialHomeomorph (c.chartAt y) (c.chart_mem_atlas y)).isOpen_inter_preimage_symm hv
      refine ⟨_, _, hU, hV, ⟨(c.chartAt x).map_source (c.mem_chart_source x), ?_⟩,
        ⟨(c.chartAt y).map_source (c.mem_chart_source y), ?_⟩, ?_⟩
      · show (c.chartAt x).symm (c.chartAt x x) ∈ u
        rw [(c.chartAt x).left_inv (c.mem_chart_source x)]
        exact hxu
      · show (c.chartAt y).symm (c.chartAt y y) ∈ v
        rw [(c.chartAt y).left_inv (c.mem_chart_source y)]
        exact hyv
      · refine huv.mono ?_ ?_
        · rintro p ⟨⟨_, hp⟩, hps⟩
          show p ∈ u
          rw [← (c.chartAt x).left_inv hps]
          exact hp
        · rintro p ⟨⟨_, hp⟩, hps⟩
          show p ∈ v
          rw [← (c.chartAt y).left_inv hps]
          exact hp
    · intro h
      refine @T2Space.mk M c.toTopologicalSpace ?_
      intro x y hxy
      obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := h x y hxy
      exact ⟨_, _, hopen _ (c.chart_mem_atlas x) U hU, hopen _ (c.chart_mem_atlas y) V hV,
        ⟨hxU, c.mem_chart_source x⟩, ⟨hyV, c.mem_chart_source y⟩, hd⟩
