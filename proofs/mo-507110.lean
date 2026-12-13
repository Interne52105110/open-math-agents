import OMAStatements.S_mo_507110
import Mathlib

/-!
Differentiate the proposed primitive on the interval and squeeze the
answer between zero and the reciprocal of the upper endpoint. Factor
the remaining denominator into the two given nonzero factors.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_507110.main := by
  constructor
  · intro M hM
    let g (s : ℝ) := 1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3
    have he (R : ℝ) (hr : 0 ≤ R) :
        (∫ s in (0 : ℝ)..R, g s) = R / (R + M) ^ 2 := by
      have pos (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) R) : 0 < s + M := by
        rw [Set.uIcc_of_le hr] at hs
        exact add_pos_of_nonneg_of_pos hs.1 hM
      have hd (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) R) :
          HasDerivAt (fun t => t / (t + M) ^ 2) (g s) s := by
        have hp := pos s hs
        have h := (hasDerivAt_id' s).fun_div (((hasDerivAt_id' s).add_const M).fun_pow 2)
          (by dsimp; positivity)
        have heq : g s =
            (1 * (s + M) ^ 2 - s * ((↑(2 : ℕ) : ℝ) * (s + M) ^ (2 - 1 : ℕ) * 1)) /
              ((s + M) ^ 2) ^ 2 := by
          unfold g
          norm_num
          field_simp
        rw [heq]
        exact h
      have hc : ContinuousOn g (Set.uIcc (0 : ℝ) R) := by
        intro s hs
        have hp := pos s hs
        apply ContinuousAt.continuousWithinAt
        unfold g
        fun_prop (disch := positivity)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
        zero_div, sub_zero]
    refine ⟨he, ?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (nhds 0))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [he r hr.le]
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [he r hr.le, ← one_div, div_le_div_iff₀ (by positivity) hr]
      nlinarith
  · intro X b c hx hp hm
    rw [show (X + c) ^ 2 - b ^ 2 = (X + b + c) * (X - b + c) by ring]
    field_simp
    ring
