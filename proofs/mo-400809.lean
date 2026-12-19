import OMAStatements.S_mo_400809
import Mathlib

/-!
`A \ B t` is the rectangle `(t, 1] × [0, 1]`. The square with corners
`(t, 0), (1, 0), (t, 1 - t), (1, 1 - t)` (side `s = 1 - t`) has its four corners on the
left and right edges of that rectangle, hence on the frontier, and `(1, 0) ∉ B t`.
-/

open Set OMA.S_mo_400809 in
theorem OMA.solution : type_of% @OMA.S_mo_400809.main := by
  intro t h₀ h₁
  have mem_iff : ∀ x y : ℝ, (x, y) ∈ A \ B t ↔ t < x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 := by
    intro x y
    simp only [A, B, mem_sdiff, mem_prod, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hx0, hx1⟩, hy0, hy1⟩, hn⟩
      refine ⟨?_, hx1, hy0, hy1⟩
      by_contra hcon
      exact hn ⟨⟨hx0, not_lt.mp hcon⟩, hy0, hy1⟩
    · rintro ⟨hx, hx1, hy0, hy1⟩
      exact ⟨⟨⟨by linarith, hx1⟩, hy0, hy1⟩, fun h => by linarith [h.1.2]⟩
  have left_edge : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → (t, y) ∈ frontier (A \ B t) := by
    intro y hy0 hy1
    refine ⟨?_, fun h => ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      have hm : 0 < min (ε / 2) ((1 - t) / 2) := lt_min (by positivity) (by linarith)
      have hm1 : min (ε / 2) ((1 - t) / 2) ≤ ε / 2 := min_le_left _ _
      have hm2 : min (ε / 2) ((1 - t) / 2) ≤ (1 - t) / 2 := min_le_right _ _
      refine ⟨(t + min (ε / 2) ((1 - t) / 2), y), (mem_iff _ _).mpr ⟨by linarith, by linarith,
        hy0, hy1⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
        show t - (t + min (ε / 2) ((1 - t) / 2)) = -min (ε / 2) ((1 - t) / 2) by ring, abs_neg,
        abs_of_pos hm]
      linarith
    · have h' := (mem_iff t y).mp (interior_subset h)
      exact lt_irrefl _ h'.1
  have right_edge : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ((1 : ℝ), y) ∈ frontier (A \ B t) := by
    intro y hy0 hy1
    refine ⟨subset_closure ((mem_iff _ _).mpr ⟨h₁, le_rfl, hy0, hy1⟩), fun h => ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h
    obtain ⟨ε, hε, hball⟩ := h
    have hin : ((1 + ε / 2, y) : ℝ × ℝ) ∈ Metric.ball ((1, y) : ℝ × ℝ) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
        show 1 + ε / 2 - 1 = ε / 2 by ring, abs_of_pos (by positivity)]
      linarith
    have h' := (mem_iff _ _).mp (hball hin)
    linarith [h'.2.1]
  refine ⟨t, 0, 1 - t, by linarith, left_edge 0 le_rfl zero_le_one, ?_, ?_, ?_, ?_⟩
  · rw [show t + (1 - t) = 1 by ring]
    exact right_edge 0 le_rfl zero_le_one
  · rw [zero_add]
    exact left_edge _ (by linarith) (by linarith)
  · rw [show t + (1 - t) = 1 by ring, zero_add]
    exact right_edge _ (by linarith) (by linarith)
  · rw [show t + (1 - t) = 1 by ring]
    simp only [B, mem_prod, mem_Icc]
    intro h
    linarith [h.1.2]
