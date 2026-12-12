import OMAStatements.S_mo_501691
import Mathlib

/-!
The norm bound gives convergence and the two geometric series identities.
-/

theorem OMA.solution : type_of% @OMA.S_mo_501691.main := by
  intro A _ _ _ x h
  exact ⟨summable_geometric_of_norm_lt_one h, isUnit_one_sub_of_norm_lt_one h,
    mul_neg_geom_series x h, geom_series_mul_neg x h⟩
