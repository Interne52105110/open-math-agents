import OMAStatements.S_mo_368321
import Mathlib

/-!
Chain rule in time: the derivative of `exp (T s)` at `t` is `exp (T t) * T'(t)` and `T t = f x`.
Product rule in space: the derivative of `exp (f y) * g y` at `x` is
`exp (f x) * g x * g x + exp (f x) * b`, which is the same quantity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hf hg hTt hT
  refine ⟨?_, ?_⟩
  · have h := hT.exp
    rw [hTt] at h
    exact h
  · exact ((hf x).exp.mul hg).congr_deriv (by ring)
