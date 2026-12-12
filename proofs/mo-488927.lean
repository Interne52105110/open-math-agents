import OMAStatements.S_mo_488927
import Mathlib

/-!
Part 1 is `disjoint_ball_ball_iff`. For part 2, one direction is the triangle inequality;
conversely the point of the segment `[c₁, c₂]` with parameter `r₁ / (r₁ + r₂)` lies in both
closed disks. Part 3 combines both.
-/

theorem OMA.solution : type_of% @OMA.S_mo_488927.main := by
  intro c₁ c₂ r₁ r₂ h1 h2
  have hA : Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂) ↔ r₁ + r₂ ≤ dist c₁ c₂ :=
    disjoint_ball_ball_iff h1 h2
  have hs : 0 < r₁ + r₂ := by linarith
  have hB : (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty ↔
      dist c₁ c₂ ≤ r₁ + r₂ := by
    refine ⟨Metric.dist_le_add_of_nonempty_closedBall_inter_closedBall, fun hd => ?_⟩
    have h1t : 1 - r₁ / (r₁ + r₂) = r₂ / (r₁ + r₂) := by
      rw [eq_div_iff hs.ne', sub_mul, div_mul_cancel₀ _ hs.ne']
      ring
    refine ⟨AffineMap.lineMap c₁ c₂ (r₁ / (r₁ + r₂) : ℝ), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_lineMap_left, Real.norm_of_nonneg (div_nonneg h1.le hs.le)]
      calc r₁ / (r₁ + r₂) * dist c₁ c₂ ≤ r₁ / (r₁ + r₂) * (r₁ + r₂) :=
            mul_le_mul_of_nonneg_left hd (div_nonneg h1.le hs.le)
        _ = r₁ := div_mul_cancel₀ _ hs.ne'
    · rw [Metric.mem_closedBall, dist_lineMap_right, h1t,
        Real.norm_of_nonneg (div_nonneg h2.le hs.le)]
      calc r₂ / (r₁ + r₂) * dist c₁ c₂ ≤ r₂ / (r₁ + r₂) * (r₁ + r₂) :=
            mul_le_mul_of_nonneg_left hd (div_nonneg h2.le hs.le)
        _ = r₂ := div_mul_cancel₀ _ hs.ne'
  refine ⟨hA, hB, fun hdisj => ?_⟩
  rw [hB]
  exact ⟨fun h => le_antisymm h (hA.mp hdisj), fun h => h.le⟩
