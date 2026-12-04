import OMAStatements.S_mo_123034
import Mathlib

/-!
Kuratowski embedding: send a vertex `v` to the function `w ↦ dist v w`. In the sup distance on
functions, the distance between the images of `u` and `v` is at most `dist u v` by the triangle
inequality, and it is at least `dist u v` by evaluating at `w = v`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_123034.main := by
  intro Component _ Vertex _ _
  refine ⟨fun c v w => dist v w, fun c v w => rfl, fun c u v => ?_⟩
  apply le_antisymm
  · rw [dist_pi_le_iff dist_nonneg]
    intro w
    rw [Real.dist_eq]
    exact abs_dist_sub_le u v w
  · have h : dist (dist u v) (dist v v) ≤ dist (fun w => dist u w) (fun w => dist v w) :=
      dist_le_pi_dist (fun w => dist u w) (fun w => dist v w) v
    rw [Real.dist_eq, dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h
    exact h
