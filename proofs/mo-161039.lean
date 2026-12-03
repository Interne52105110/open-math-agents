import OMAStatements.S_mo_161039
import Mathlib

/-!
Polar coordinates: write the integral against the density, drop the null point 0, transport along
`homeomorphUnitSphereProd` (measure preserving onto `toSphere × volumeIoiPow d`), apply Tonelli and
unfold `volumeIoiPow` as Lebesgue measure on `(0, ∞)` with density `r ^ d`.
-/

open MeasureTheory Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_161039.main := by
  intro d μ v _ h hh
  have hρ : Measurable (OMA.S_mo_161039.gaussianDensity μ v) := by
    unfold OMA.S_mo_161039.gaussianDensity
    fun_prop
  have hn : Measurable (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖x‖⁻¹ • x) := by fun_prop
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) - 1 = d := by simp
  have hprod : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × Ioi (0 : ℝ) =>
      OMA.S_mo_161039.gaussianDensity μ v (p.2.val • p.1.val) * h p.1.val) :=
    (hρ.comp ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst))).mul
      (hh.comp (measurable_subtype_coe.comp measurable_fst))
  calc ∫⁻ x, h (‖x‖⁻¹ • x) ∂(volume.withDensity (OMA.S_mo_161039.gaussianDensity μ v))
      = ∫⁻ x, OMA.S_mo_161039.gaussianDensity μ v x * h (‖x‖⁻¹ • x) :=
        lintegral_withDensity_eq_lintegral_mul _ hρ (hh.comp hn)
    _ = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          OMA.S_mo_161039.gaussianDensity μ v x * h (‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹ •
            (x : EuclideanSpace ℝ (Fin (d + 1)))) ∂(volume.comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl
          (fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
            OMA.S_mo_161039.gaussianDensity μ v x * h (‖x‖⁻¹ • x)),
          restrict_compl_singleton]
    _ = ∫⁻ p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × Ioi (0 : ℝ),
          OMA.S_mo_161039.gaussianDensity μ v (p.2.val • p.1.val) * h p.1.val
          ∂((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) - 1))) := by
        rw [← (Measure.measurePreserving_homeomorphUnitSphereProd
          (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))).lintegral_comp_emb
          (Homeomorph.measurableEmbedding _)
          (fun p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × Ioi (0 : ℝ) =>
            OMA.S_mo_161039.gaussianDensity μ v (p.2.val • p.1.val) * h p.1.val)]
        refine lintegral_congr fun x => ?_
        obtain ⟨x, hx⟩ := x
        have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        simp [smul_inv_smul₀ hx']
    _ = ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ∫⁻ r : Ioi (0 : ℝ),
          OMA.S_mo_161039.gaussianDensity μ v (r.val • u.val) * h u.val
          ∂(Measure.volumeIoiPow d)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
        rw [hdim, lintegral_prod _ hprod.aemeasurable]
    _ = _ := by
        refine lintegral_congr fun u => ?_
        have hm : Measurable (fun r : ℝ =>
            OMA.S_mo_161039.gaussianDensity μ v (r • u.val) * ENNReal.ofReal (r ^ d)) := by
          fun_prop
        have hg : Measurable (fun r : Ioi (0 : ℝ) =>
            OMA.S_mo_161039.gaussianDensity μ v (r.val • u.val) * h u.val) :=
          (hρ.comp (measurable_subtype_coe.smul_const _)).mul_const _
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
        simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ d) *
            (OMA.S_mo_161039.gaussianDensity μ v (r • u.val) * h u.val)),
          ← lintegral_const_mul _ hm]
        refine lintegral_congr fun r => ?_
        ring
