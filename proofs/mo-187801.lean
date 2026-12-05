import OMAStatements.S_mo_187801
import Mathlib

/-!
A finite computation: the five points are listed explicitly, their first coordinates are
distinct and positive, and each curve identity is a closed integer computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_187801.main := by
  refine ⟨by decide, by decide, ?_⟩
  simp only [OMA.S_mo_187801.points, Finset.mem_insert, Finset.mem_singleton]
  rintro p (rfl | rfl | rfl | rfl | rfl) <;> norm_num [OMA.S_mo_187801.onCurve]
