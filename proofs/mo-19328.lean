import OMAStatements.S_mo_19328
import Mathlib

/-!
Extend uniformly from the dense open ball. If a boundary point mapped into the
complement, the continuous inverse chart would give it an interior limit.
-/

open OMA.S_mo_19328 Metric Set Topology Filter in
theorem OMA.solution : type_of% @OMA.S_mo_19328.main := by
  intro Y _ _ _ X _ _ n _ _ _ _
  let _ : UniformSpace Y := uniformSpaceOfCompactR1
  have hi : IsUniformInducing (incl n) :=
    (isUniformEmbedding_set_inclusion ball_subset_closedBall).isUniformInducing
  constructor
  · rintro ⟨h, F, hF, he, _⟩
    refine ⟨h, ?_⟩
    rw [show Subtype.val ∘ h = F ∘ incl n from (funext he).symm]
    exact (CompactSpace.uniformContinuous_of_continuous hF).comp hi.uniformContinuous
  · rintro ⟨h, hu⟩
    have hd : DenseRange (incl n) := by
      unfold incl
      rw [denseRange_inclusion_iff]
      exact (closure_ball _ one_ne_zero).symm.subset
    let F := (hi.isDenseInducing hd).extend (Subtype.val ∘ h)
    refine ⟨h, F, (uniformContinuous_uniformly_extend hi hd hu).continuous,
      uniformly_extend_of_ind hi hd hu, ?_⟩
    intro z hz
    by_contra hn
    let y : ↥(Xᶜ) := ⟨F z, hn⟩
    let l := comap (incl n) (𝓝 z)
    have : l.NeBot := (hi.isDenseInducing hd).comap_nhds_neBot z
    have ht : Tendsto h l (𝓝 y) := tendsto_subtype_rng.mpr (uniformly_extend_spec hi hd hu z)
    have ht' : Tendsto (incl n) l (𝓝 (incl n (h.symm y))) := by
      have hh := hi.uniformContinuous.continuous.continuousAt.tendsto.comp
        (h.symm.continuous.continuousAt.tendsto.comp ht)
      simpa [Function.comp_def] using hh
    have he : z = incl n (h.symm y) := tendsto_nhds_unique tendsto_comap ht'
    rw [he] at hz
    exact (mem_ball.mp (h.symm y).property).ne (mem_sphere.mp hz)
