import OMAStatements.S_mo_434497
import Mathlib

/-!
Integrating the slice bounds gives continuity and coercivity of the averaged form.
Apply Lax-Milgram to the Riesz representative of the functional.
-/

open MeasureTheory Set InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_434497.main := by
  intro V _ _ _ R M α B hR _ hα hi hb hc f
  have hr : -R ≤ R := by linarith
  let A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u v => ∫ z in (-R)..R, B z u v)
    (by
      intro u w v
      simp only [map_add, add_apply]
      exact intervalIntegral.integral_add (hi u v) (hi w v))
    (by
      intro c u v
      simp only [map_smul, smul_apply, intervalIntegral.integral_smul])
    (by
      intro u v w
      simp only [map_add]
      exact intervalIntegral.integral_add (hi u v) (hi u w))
    (by
      intro c u v
      simp only [map_smul, intervalIntegral.integral_smul])
  have bound : ∀ u v, ‖A u v‖ ≤ (2 * R * M) * ‖u‖ * ‖v‖ := by
    intro u v
    change ‖∫ z in (-R)..R, B z u v‖ ≤ _
    calc
      _ ≤ M * ‖u‖ * ‖v‖ * |R - -R| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        rw [uIoc_of_le hr]
        intro z hz
        rw [Real.norm_eq_abs]
        exact hb z (Ioc_subset_Icc_self hz) u v
      _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr hr)]; ring
  let T := A.mkContinuous₂ (2 * R * M) bound
  have co : IsCoercive T := by
    refine ⟨2 * R * α, by positivity, fun u => ?_⟩
    calc
      _ = ∫ _z in (-R)..R, α * ‖u‖ * ‖u‖ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ _ := intervalIntegral.integral_mono_on hr intervalIntegrable_const (hi u u)
        (fun z hz => hc z hz u)
  let y := (toDual ℝ V).symm f
  refine ⟨co.continuousLinearEquivOfBilin.symm y, ?_, ?_⟩
  · intro v
    change T _ v = f v
    rw [← co.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact toDual_symm_apply
  · intro u hu
    apply co.continuousLinearEquivOfBilin.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (co.unique_continuousLinearEquivOfBilin (fun v =>
      (toDual_symm_apply (y := f) (x := v)).trans (hu v).symm)).symm
