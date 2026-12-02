import OMAStatements.S_mo_478017
import Mathlib

/-!
The two equations have the trivial solution `C = 0`, `v = 0`: every term contains `C`, `v` or the
transpose of `v` as a factor, and the mean of the zero matrix is zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_478017.main := by
  intro Ω 𝕜 _ _ _ _ μ _ m n r P D x _ _ _ _ _ _ _
  refine ⟨0, 0, ?_, ?_⟩
  · ext a b
    simp [OMA.S_mo_478017.meanM]
  · ext a b
    simp [OMA.S_mo_478017.meanM]
