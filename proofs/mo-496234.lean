import OMAStatements.S_mo_496234
import Mathlib

/-!
This is Rademacher's theorem as stated in Mathlib (LipschitzWith.ae_differentiableAt), applied
to the volume measure on Euclidean space, an additive Haar measure on a finite-dimensional space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_496234.main := by
  intro n m C f hf
  exact hf.ae_differentiableAt
