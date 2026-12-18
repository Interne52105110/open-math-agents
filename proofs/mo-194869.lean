import OMAStatements.S_mo_194869
import Mathlib

/-!
Apply the Lagrange remainder theorem on the unordered interval.
-/

theorem OMA.solution : type_of% @OMA.S_mo_194869.main := by
  intro f x x₀ n hx hf hd
  exact taylor_mean_remainder_lagrange hx hf hd
