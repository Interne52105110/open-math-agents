import OMAStatements.S_mo_319960
import Mathlib

/-!
Realize each row and the test function in real L². Apply Cauchy–Schwarz pointwise and integrate the resulting integrable majorant.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_319960.main := by
  intro X _ μ K f hm hf hk hg hi ha
  have pair (u v : X → ℝ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      inner ℝ (hu.toLp u) (hv.toLp v) = ∫ y, u y * v y ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with y hy hy'
    rw [hy, hy', Real.inner_apply, mul_comm]
  have sq (u : X → ℝ) (hu : MemLp u 2 μ) :
      (∫ y, (u y)^2 ∂μ) = ‖hu.toLp u‖^2 := by
    simpa only [pow_two] using (pair u u hu hu).symm.trans (real_inner_self_eq_norm_sq _)
  have bound (x : X) : (∫ y, K x y * f y ∂μ)^2 ≤
      (∫ y, (K x y)^2 ∂μ) * (∫ y, (f y)^2 ∂μ) := by
    have hu := (memLp_two_iff_integrable_sq (hm x)).mpr (hk x)
    have hv := (memLp_two_iff_integrable_sq hf).mpr hg
    rw [← pair _ _ hu hv, sq _ hu, sq _ hv, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
  have major := hi.mul_const (∫ y, (f y)^2 ∂μ)
  have h := major.mono' (show AEStronglyMeasurable (fun x => (∫ y, K x y * f y ∂μ)^2) μ from
    by simp only [pow_two]; exact ha.mul ha) (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact bound x)
  exact ⟨h, (integral_mono h major bound).trans_eq (integral_mul_const _ _)⟩
