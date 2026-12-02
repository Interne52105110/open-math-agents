import OMAStatements.S_mo_184984
import Mathlib

/-!
The Laplacian matrix of a simple graph is positive semidefinite (`SimpleGraph.posSemidef_lapMatrix`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_184984.main :=
  fun _ _ _ G _ => SimpleGraph.posSemidef_lapMatrix ℝ G
