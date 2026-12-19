import OMAStatements.S_mo_123478
import Mathlib

/-!
The convex hull of a finite set is compact, hence closed in a normed space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_123478.main := by
  intro E _ _ s
  have hc := s.finite_toSet.isCompact_convexHull ℝ
  exact ⟨hc, hc.isClosed⟩
