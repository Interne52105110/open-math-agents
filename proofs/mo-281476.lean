import OMAStatements.S_mo_281476
import Mathlib

/-!
Projection onto the zero subspace is the zero map and projection onto the whole space is the
identity, so the two norms are 0 and the norm of x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_281476.main := by
  intro E _ _ _ x
  refine ⟨?_, ?_⟩
  · rw [Submodule.starProjection_bot]
    simp
  · rw [Submodule.starProjection_top]
    simp
