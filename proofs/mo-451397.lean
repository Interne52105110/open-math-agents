import OMAStatements.S_mo_451397
import Mathlib

/-!
Take `b = π`, `lam = 1`, `u = sin`. On `(0, 1)` we have `0 < sin x ≤ x`, so
`x ^ (-α) ≤ |sin x| ^ (-α)`; integrability of `|sin| ^ (-α)` would give integrability of
`x ^ (-α)` on `(0, 1)`, i.e. `-1 < -α`.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_451397.main := by
  refine ⟨Real.pi, 1, Real.sin, Real.pi_pos, one_pos, Real.contDiff_sin, Real.sin_zero,
    Real.sin_pi, ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩,
    fun x _ => ?_, fun α hα hint => ?_⟩
  · rw [Real.sin_pi_div_two]
    exact one_ne_zero
  · rw [Real.deriv_sin, Real.deriv_cos]
    ring
  · by_contra hcon
    rw [not_lt] at hcon
    have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo 0 Real.pi :=
      Ioo_subset_Ioo_right (by linarith [Real.pi_gt_three])
    have h1 : IntegrableOn (fun x : ℝ => x ^ (-α)) (Ioo 0 1) := by
      refine Integrable.mono' (hint.mono_set hsub)
        ((measurable_id.pow_const (-α)).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      have hsin : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_gt_three])
      have hle : Real.sin x ≤ x := Real.sin_le hx.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _), abs_of_pos hsin]
      exact Real.rpow_le_rpow_of_nonpos hsin hle (by linarith)
    have h2 := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp h1
    linarith
