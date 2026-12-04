import OMAStatements.S_mo_236784
import Mathlib

/-!
Expand: `i (d x + θ * x) = i (d x) + i θ * x - θ * i x` by additivity of `i` and the hypothesis,
and `nabla (i x) = d (i x) + θ * i x`. The terms `θ * i x` cancel, and so do `d (i x)` and
`i (d x)`, leaving `-(i θ * x)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236784.main := by
  intro A _ d i θ h nabla L x
  show d (i x) + i (d x) - (i (d x + θ * x) + (d (i x) + θ * i x)) = -(i θ) * x
  rw [map_add, h, neg_mul]
  abel
