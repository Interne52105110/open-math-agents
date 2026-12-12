import OMAStatements.S_mo_121786
import Mathlib

/-!
`f` vanishes on `ker J` (an isometry kills only norm-zero vectors), so it induces a functional
on `range J` of norm at most `‖f‖`. Hahn-Banach extends it to `G` on `E × F` with
`‖G‖ ≤ ‖f‖`; take `ψ₀ = G ∘ inl` and `ψ₁ = G ∘ inr`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_121786.main := by
  intro W E F _ _ _ _ _ _ J hJ f
  have hker : LinearMap.ker (J : W →ₗ[ℝ] E × F) ≤ LinearMap.ker (f : W →ₗ[ℝ] ℝ) := by
    intro w hw
    have hw' : J w = 0 := hw
    have h0 : ‖w‖ = 0 := by rw [← hJ w, hw', norm_zero]
    have h1 := f.le_opNorm w
    rw [h0, mul_zero] at h1
    show f w = 0
    exact norm_le_zero_iff.mp h1
  let g₀ : LinearMap.range (J : W →ₗ[ℝ] E × F) →ₗ[ℝ] ℝ :=
    (LinearMap.ker (J : W →ₗ[ℝ] E × F)).liftQ (f : W →ₗ[ℝ] ℝ) hker ∘ₗ
      (J : W →ₗ[ℝ] E × F).quotKerEquivRange.symm.toLinearMap
  have hg₀ : ∀ w : W,
      g₀ ⟨(J : W →ₗ[ℝ] E × F) w, LinearMap.mem_range_self _ w⟩ = f w := by
    intro w
    show (LinearMap.ker (J : W →ₗ[ℝ] E × F)).liftQ (f : W →ₗ[ℝ] ℝ) hker
      ((J : W →ₗ[ℝ] E × F).quotKerEquivRange.symm
        ⟨(J : W →ₗ[ℝ] E × F) w, LinearMap.mem_range_self _ w⟩) = f w
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hbound : ∀ y, ‖g₀ y‖ ≤ ‖f‖ * ‖y‖ := by
    rintro ⟨y, w, rfl⟩
    have e2 : ‖(⟨(J : W →ₗ[ℝ] E × F) w, LinearMap.mem_range_self _ w⟩ :
        LinearMap.range (J : W →ₗ[ℝ] E × F))‖ = ‖w‖ := hJ w
    rw [hg₀ w, e2]
    exact f.le_opNorm w
  obtain ⟨G, hG, hGn⟩ :=
    exists_extension_norm_eq (LinearMap.range (J : W →ₗ[ℝ] E × F)) (g₀.mkContinuous ‖f‖ hbound)
  have hGle : ‖G‖ ≤ ‖f‖ := by
    rw [hGn]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _
  have hGJ : ∀ w, G (J w) = f w := fun w =>
    (hG ⟨(J : W →ₗ[ℝ] E × F) w, LinearMap.mem_range_self _ w⟩).trans (hg₀ w)
  have hsplit : ∀ x : E × F, G x = G (x.1, 0) + G (0, x.2) := by
    intro x
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨G.comp (ContinuousLinearMap.inl ℝ E F), G.comp (ContinuousLinearMap.inr ℝ E F),
    ?_, ?_, ?_, ?_⟩
  · intro w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    rw [← hsplit, hGJ]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    calc ‖G (x, 0)‖ ≤ ‖G‖ * ‖((x, 0) : E × F)‖ := G.le_opNorm _
      _ ≤ ‖f‖ * ‖x‖ := by
        rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg x)]
        exact mul_le_mul_of_nonneg_right hGle (norm_nonneg x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    calc ‖G (0, x)‖ ≤ ‖G‖ * ‖((0, x) : E × F)‖ := G.le_opNorm _
      _ ≤ ‖f‖ * ‖x‖ := by
        rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg x)]
        exact mul_le_mul_of_nonneg_right hGle (norm_nonneg x)
  · intro x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    rw [← hsplit, ← Real.norm_eq_abs]
    exact (G.le_opNorm x).trans (mul_le_mul_of_nonneg_right hGle (norm_nonneg x))
