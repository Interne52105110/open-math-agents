import OMAStatements.S_mo_485951
import Mathlib

/-!
The quantile function of the (continuous, since μ has no atoms) distribution function F = cdf μ,
e u = sInf {x | u ≤ F x}, satisfies e u ≤ x ↔ u ≤ F x and F (e u) = u. Hence e is injective and
measurable, thus a measurable embedding (Ioo 0 1 is standard Borel), and the image of the uniform
measure gives Iic x the mass of Ioo 0 1 ∩ Iic (F x), which is F x = μ (Iic x).
-/

open MeasureTheory Set Filter Topology ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_485951.main := by
  intro μ _ _
  have hcont : Continuous (cdf μ) := by
    rw [continuous_iff_continuousAt]
    intro a
    have h1 : (cdf μ).measure {a} = 0 := by rw [measure_cdf]; exact measure_singleton a
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h1
    have h2 : Function.leftLim (cdf μ) a ≤ cdf μ a := (monotone_cdf μ).leftLim_le le_rfl
    have h3 : Function.rightLim (cdf μ) a = cdf μ a := StieltjesFunction.rightLim_eq _ a
    exact (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim.2 (by rw [h3]; linarith)
  have hbot : ∀ u : ℝ, 0 < u → ∃ x₀ : ℝ, ∀ y ≤ x₀, cdf μ y < u := by
    intro u hu
    exact Filter.eventually_atBot.1 ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu))
  have htop : ∀ u : ℝ, u < 1 → {x | u ≤ cdf μ x}.Nonempty := by
    intro u hu
    exact ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu)).exists.imp fun x hx => hx.le
  have hlb : ∀ u : ℝ, 0 < u → BddBelow {x | u ≤ cdf μ x} := by
    intro u hu
    obtain ⟨x₀, hx₀⟩ := hbot u hu
    exact ⟨x₀, fun x hx => le_of_not_gt fun h => absurd hx (not_le.2 (hx₀ x h.le))⟩
  let e : Ioo (0:ℝ) 1 → ℝ := fun u => sInf {x | (u:ℝ) ≤ cdf μ x}
  have hgal : ∀ u : Ioo (0:ℝ) 1, ∀ x, e u ≤ x ↔ (u:ℝ) ≤ cdf μ x := by
    intro u x
    have hbd := hlb u u.2.1
    have hcl : IsClosed {x | (u:ℝ) ≤ cdf μ x} := isClosed_le continuous_const hcont
    have hmem : (u:ℝ) ≤ cdf μ (e u) := hcl.csInf_mem (htop u u.2.2) hbd
    constructor
    · intro h
      exact le_trans hmem ((monotone_cdf μ) h)
    · intro h
      exact csInf_le hbd h
  have heq : ∀ u : Ioo (0:ℝ) 1, cdf μ (e u) = u := by
    intro u
    have hge : (u:ℝ) ≤ cdf μ (e u) := (hgal u (e u)).1 le_rfl
    apply le_antisymm _ hge
    obtain ⟨x₀, hx₀⟩ := hbot u u.2.1
    have hx₀e : x₀ ≤ e u := by
      by_contra h
      rw [not_le] at h
      exact absurd hge (not_le.2 (hx₀ _ h.le))
    obtain ⟨y, -, hFy⟩ := intermediate_value_Icc hx₀e hcont.continuousOn
      ⟨(hx₀ x₀ le_rfl).le, hge⟩
    rw [← hFy]
    exact monotone_cdf μ ((hgal u y).2 hFy.ge)
  have hinj : Function.Injective e := by
    intro u v h
    exact Subtype.ext (by rw [← heq u, ← heq v, h])
  have hpre : ∀ x, e ⁻¹' Iic x = Subtype.val ⁻¹' Iic (cdf μ x) := by
    intro x
    ext u
    exact hgal u x
  have hmeas : Measurable e := measurable_of_Iic fun x => by
    rw [hpre]
    exact measurable_subtype_coe measurableSet_Iic
  have : StandardBorelSpace (Ioo (0:ℝ) 1) := measurableSet_Ioo.standardBorel
  have hemb : MeasurableEmbedding e := hmeas.measurableEmbedding hinj
  refine ⟨e, hemb, ?_⟩
  refine (Measure.ext_of_Iic μ _ fun x => ?_).symm
  rw [Measure.map_apply hmeas measurableSet_Iic, hpre, comap_subtype_coe_apply measurableSet_Ioo,
    Subtype.image_preimage_coe, ← ofReal_cdf]
  have hc1 := cdf_le_one μ x
  apply le_antisymm
  · calc ENNReal.ofReal (cdf μ x) = volume (Ioo 0 (cdf μ x)) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume (Ioo (0:ℝ) 1 ∩ Iic (cdf μ x)) :=
        measure_mono (fun y hy => ⟨⟨hy.1, hy.2.trans_le hc1⟩, hy.2.le⟩)
  · calc volume (Ioo (0:ℝ) 1 ∩ Iic (cdf μ x)) ≤ volume (Ioc 0 (cdf μ x)) :=
        measure_mono (fun y hy => ⟨hy.1.1, hy.2⟩)
      _ = _ := by rw [Real.volume_Ioc, sub_zero]
