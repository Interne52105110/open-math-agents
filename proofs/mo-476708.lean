import OMAStatements.S_mo_476708
import Mathlib

/-!
The disc is homeomorphic to the plane (`Homeomorph.unitBall`). A holomorphic map from the punctured
disc to the disc is bounded, so it extends by the removable singularity theorem; the value at 0
has norm at most 1, and norm 1 is excluded by the maximum modulus principle. The map z ↦ z⁻¹ does
not extend to a holomorphic map on the disc since its norm tends to infinity at 0.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_476708.main := by
  intro Ext
  have hD : Metric.ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds 0 one_pos
  refine ⟨⟨(Homeomorph.unitBall (E := ℂ)).symm.trans (Homeomorph.Set.univ ℂ).symm⟩, ?_, ?_⟩
  · intro g hg hval
    have hb : BddAbove (norm ∘ g '' (Metric.ball (0:ℂ) 1 \ {0})) :=
      ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact (mem_ball_zero_iff.mp (hval z hz)).le⟩
    have hG := Complex.differentiableOn_update_limUnder_of_bddAbove hD hg hb
    set G := Function.update g 0 (limUnder (𝓝[≠] (0:ℂ)) g) with hGdef
    have hagree : ∀ z ∈ Metric.ball (0:ℂ) 1 \ {0}, G z = g z := fun z hz =>
      Function.update_of_ne hz.2 _ _
    have hcont : ContinuousAt G 0 := (hG.differentiableAt hD).continuousAt
    have hle : ‖G 0‖ ≤ 1 := by
      have ht : Tendsto (fun z => ‖G z‖) (𝓝[≠] (0:ℂ)) (𝓝 ‖G 0‖) :=
        hcont.norm.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hD] with z hz hzD
      rw [hagree z ⟨hzD, hz⟩]
      exact (mem_ball_zero_iff.mp (hval z ⟨hzD, hz⟩)).le
    have hlt : ‖G 0‖ < 1 := by
      rcases hle.lt_or_eq with h | h
      · exact h
      · exfalso
        have hmax : IsMaxOn (norm ∘ G) (Metric.ball (0:ℂ) 1) 0 := by
          intro z hz
          show ‖G z‖ ≤ ‖G 0‖
          rw [h]
          by_cases hz0 : z = 0
          · rw [hz0, h]
          · rw [hagree z ⟨hz, hz0⟩]
            exact (mem_ball_zero_iff.mp (hval z ⟨hz, hz0⟩)).le
        have hc := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
          (convex_ball (0:ℂ) 1).isPreconnected Metric.isOpen_ball hG
          (Metric.mem_ball_self one_pos) hmax
        have hhalf : (1/2:ℂ) ∈ Metric.ball (0:ℂ) 1 \ {0} := by
          refine ⟨?_, ?_⟩
          · rw [mem_ball_zero_iff]
            norm_num
          · norm_num
        have e := hc hhalf.1
        simp only [Function.comp_apply, Function.const_apply] at e
        rw [h, hagree _ hhalf] at e
        have := mem_ball_zero_iff.mp (hval _ hhalf)
        linarith
    refine ⟨G, hG, fun z hz => ?_, hagree⟩
    by_cases hz0 : z = 0
    · rw [hz0, mem_ball_zero_iff]
      exact hlt
    · rw [hagree z ⟨hz, hz0⟩]
      exact hval z ⟨hz, hz0⟩
  · intro hExt
    obtain ⟨G, hG, -, hGeq⟩ := hExt (fun z => z⁻¹)
      (differentiableOn_id.inv fun z hz => hz.2) (fun _ _ => Set.mem_univ _)
    have hcont : ContinuousAt G 0 := (hG.differentiableAt hD).continuousAt
    have ht : Tendsto (fun z => ‖G z‖) (𝓝[≠] (0:ℂ)) (𝓝 ‖G 0‖) :=
      hcont.norm.tendsto.mono_left nhdsWithin_le_nhds
    have hinf : Tendsto (fun z => ‖G z‖) (𝓝[≠] (0:ℂ)) atTop := by
      refine tendsto_norm_inv_nhdsNE_zero_atTop.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hD] with z hz hzD
      rw [hGeq z ⟨hzD, hz⟩]
    exact not_tendsto_nhds_of_tendsto_atTop hinf _ ht
