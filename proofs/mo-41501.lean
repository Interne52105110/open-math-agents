import OMAStatements.S_mo_41501
import Mathlib

/-!
Use symmetry and nonnegativity, then apply the triangle inequality with the first finite leg.
-/

open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_41501.main := by
  intro X _ s t u
  exact ⟨hausdorffDist_nonneg, hausdorffDist_comm, fun h _ => hausdorffDist_triangle h⟩
