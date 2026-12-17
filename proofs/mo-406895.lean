import OMAStatements.S_mo_406895
import Mathlib

/-!
Apply distance preservation to each isometry and cancel the inverse.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406895.main := by
  intro X _ e f x y
  exact ⟨e.dist_eq x y, (e.trans f).dist_eq x y, e.symm_apply_apply x⟩
