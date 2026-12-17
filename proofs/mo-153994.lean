import OMAStatements.S_mo_153994
import Mathlib

/-!
Use symmetry of the adjacency matrix.
Its entries are determined by adjacency, which is irreflexive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_153994.main := by
  intro V _ _ G _
  refine ⟨G.isSymm_adjMatrix, ?_, ?_⟩
  · intro v
    simp [SimpleGraph.adjMatrix_apply]
  · intro u v h
    rw [SimpleGraph.adjMatrix_apply, if_pos h]
