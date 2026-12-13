import OMAStatements.S_mo_345785
import Mathlib

/-!
Both endpoint distances from the midpoint are half the original distance.
The triangle inequality then bounds the distances from any point of the smaller ball.
-/

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R h
  have ha : dist (midpoint ℝ a b) a = dist a b / 2 := by
    rw [dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hb : dist (midpoint ℝ a b) b = dist a b / 2 := by
    rw [dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  constructor
  · exact ⟨Metric.mem_closedBall.mpr (by linarith), Metric.mem_closedBall.mpr (by linarith)⟩
  · intro x hx
    rw [Metric.mem_closedBall] at hx
    exact ⟨Metric.mem_closedBall.mpr (by linarith [dist_triangle x (midpoint ℝ a b) a]),
      Metric.mem_closedBall.mpr (by linarith [dist_triangle x (midpoint ℝ a b) b])⟩
