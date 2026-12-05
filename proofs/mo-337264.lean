import OMAStatements.S_mo_337264
import Mathlib

/-!
The first three clauses are standard facts about sin. For the last one, on (0,1) the integrand has
norm sin y / y ^ (1 + 2 s) and sin y is at least 2 y / π, so y ^ (-2 s) is bounded by π / 2 times
the norm of the integrand; integrability would make y ^ (-2 s) integrable near 0, forcing -2 s > -1.
-/

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_337264.main := by
  refine ⟨Real.contDiff_sin, fun x => ⟨abs_sin_le_one x, ?_, ?_⟩, ?_, ?_⟩
  · rw [Real.deriv_sin]
    exact abs_cos_le_one x
  · rw [Real.deriv_sin, Real.deriv_cos, abs_neg]
    exact abs_sin_le_one x
  · rw [frontier_Ioo zero_lt_one]
    exact Set.mem_insert _ _
  · intro s hs1 _ hint
    have hbound : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ‖y ^ (-(2 * s))‖ ≤
        π / 2 * ‖(Real.sin 0 - Real.sin y) / |0 - y| ^ (1 + 2 * s)‖ := by
      intro y hy
      have hy0 : 0 < y := hy.1
      have hpos : 0 < y ^ (2 * s) := rpow_pos_of_pos hy0 _
      have hsin : 2 / π * y ≤ Real.sin y :=
        mul_le_sin hy0.le (by linarith [pi_gt_three, hy.2])
      have hsinpos : 0 < Real.sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_gt_three, hy.2])
      have habs : |0 - y| = y := by rw [zero_sub, abs_neg, abs_of_pos hy0]
      have hF : ‖(Real.sin 0 - Real.sin y) / |0 - y| ^ (1 + 2 * s)‖ = Real.sin y / (y * y ^ (2 * s)) := by
        rw [Real.norm_eq_abs, habs, sin_zero, zero_sub, neg_div, abs_neg, rpow_add hy0, rpow_one,
          abs_of_pos (div_pos hsinpos (mul_pos hy0 hpos))]
      have h2 : π / 2 * (2 / π * y) = y := by
        rw [← mul_assoc, div_mul_div_comm, mul_comm π 2, div_self (by positivity), one_mul]
      have h : y ≤ π / 2 * Real.sin y :=
        h2.symm.le.trans (mul_le_mul_of_nonneg_left hsin (by positivity))
      rw [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hy0 _), rpow_neg hy0.le, hF]
      calc (y ^ (2 * s))⁻¹ = y / (y * y ^ (2 * s)) := by
            rw [div_mul_eq_div_div, div_self hy0.ne', one_div]
        _ ≤ (π / 2 * Real.sin y) / (y * y ^ (2 * s)) :=
            div_le_div_of_nonneg_right h (by positivity)
        _ = π / 2 * (Real.sin y / (y * y ^ (2 * s))) := by rw [mul_div_assoc]
    have hg : MeasureTheory.IntegrableOn (fun y : ℝ => y ^ (-(2 * s))) (Set.Ioo 0 1) := by
      refine MeasureTheory.Integrable.mono' ((MeasureTheory.Integrable.norm hint).const_mul (π / 2))
        (Measurable.pow_const measurable_id _).aestronglyMeasurable ?_
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall hbound
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hg
    linarith
