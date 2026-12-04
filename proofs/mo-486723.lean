import OMAStatements.S_mo_486723
import Mathlib

/-!
Such an `η` would be continuous on the compact closed unit disc, hence bounded there by some
`C ≥ 0`. But for `r = 1 / (C + 2)` and `z = 1` the prescribed value `η r = -1 / r` has norm
`C + 2 > C`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_486723.main := by
  rintro ⟨η, hη, h⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hη.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Metric.mem_closedBall_self zero_le_one))
  have hC2 : 0 < C + 2 := by linarith
  have hr0 : (0 : ℝ) < 1 / (C + 2) := one_div_pos.mpr hC2
  have hr1 : 1 / (C + 2) < 1 := by
    rw [div_lt_one hC2]
    linarith
  have h1 := h (1 / (C + 2)) hr0 hr1 1 norm_one
  have hmem : ((1 / (C + 2) : ℝ) : ℂ) * 1 ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1.le
  have h2 := hC _ hmem
  rw [h1, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hr0.le,
    one_div_one_div] at h2
  linarith
