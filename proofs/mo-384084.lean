import OMAStatements.S_mo_384084
import Mathlib

/-!
This is Mathlib's `Convex.helly_theorem` for `E = EuclideanSpace ℝ (Fin d)`, after rewriting
`finrank ℝ (EuclideanSpace ℝ (Fin d)) = d`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_384084.main := by
  intro d ι F s hcard hconv hinter
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  exact Convex.helly_theorem (by rw [hd]; exact hcard) hconv (by rw [hd]; exact hinter)
