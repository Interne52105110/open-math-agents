import OMAStatements.S_mo_396056
import Mathlib

/-! Take `ε₁ = ε / 2`. On the annulus `x ≠ 0`, where the absolute value has derivative `1` or `-1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  refine ⟨ε / 2, by linarith, by linarith, ?_⟩
  intro x hx _
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, abs_zero] at hx
    linarith
  rcases lt_or_gt_of_ne hx0 with h | h
  · rw [deriv_abs_neg h]
    norm_num
  · rw [deriv_abs_pos h]
    exact one_ne_zero
