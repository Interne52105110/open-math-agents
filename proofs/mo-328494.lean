import OMAStatements.S_mo_328494
import Mathlib

/-!
The image of `i` is compact and contained in the open set `U`, so a thickening of it lies in `U`;
uniform closeness of `g k` to `i ∘ f k` then puts the range of `g k` in `U`. For the second part,
`r` is continuous at every point of the compact image of `i`, hence uniformly continuous along it
(Heine-Cantor at a compact set), and `r ∘ i = id` gives the estimate.
-/

theorem OMA.solution : type_of% @OMA.S_mo_328494.main := by
  intro X _ _ Y _ _ n i hi U hU hiU r hr hri f g hg hclose
  obtain ⟨δ₀, hδ₀, hth⟩ := (isCompact_range hi).exists_thickening_subset_open hU hiU
  refine ⟨(hclose δ₀ hδ₀).mono fun k hk => ?_, fun ε hε => ?_⟩
  · have hsub : Set.range (g k) ⊆ U := by
      rintro _ ⟨x, rfl⟩
      exact hth (Metric.mem_thickening_iff.2 ⟨i (f k x), Set.mem_range_self _, hk x⟩)
    exact ⟨hsub, hr.comp_continuous (hg k) fun x => hsub (Set.mem_range_self x)⟩
  · have hU' := (isCompact_range hi).uniformContinuousAt_of_continuousAt r
      (fun a ha => hr.continuousAt (hU.mem_nhds (hiU ha))) (Metric.dist_mem_uniformity hε)
    obtain ⟨δ₁, hδ₁, h⟩ := Metric.mem_uniformity_dist.1 hU'
    refine (hclose δ₁ hδ₁).mono fun k hk x => ?_
    have h2 : dist (r (i (f k x))) (r (g k x)) < ε :=
      h (a := i (f k x)) (b := g k x) (by rw [dist_comm]; exact hk x) (Set.mem_range_self _)
    rw [hri] at h2
    rw [dist_comm]
    exact h2
