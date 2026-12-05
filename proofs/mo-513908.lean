import OMAStatements.S_mo_513908
import Mathlib

/-!
Mathlib's spectral theorem: the eigenvector basis of a symmetric operator with its eigenvalues.
-/

theorem OMA.solution : type_of% @OMA.S_mo_513908.main := by
  intro E _ _ _ n T hT hn
  refine ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, fun i => ?_⟩
  simp
