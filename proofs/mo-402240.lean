import OMAStatements.S_mo_402240
import Mathlib

/-!
Identify the map with reflection in the orthogonal complement of the
unit vector. The normal space is one dimensional.
-/

open OMA.S_mo_402240 Submodule Module in
theorem OMA.solution : type_of% @OMA.S_mo_402240.main := by
  intro n u hu
  have hn : u ≠ 0 := by
    intro h
    simp [h] at hu
  have he : householder u = (ℝ ∙ u)ᗮ.reflection.toLinearMap := by
    apply LinearMap.ext
    intro v
    change v - (2 * inner ℝ u v) • u = (ℝ ∙ u)ᗮ.reflection v
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp [hu, mul_smul, two_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    simp [householder, inner_neg_left]
  · intro v
    rw [he]
    exact (ℝ ∙ u)ᗮ.reflection.norm_map v
  · rw [he]
    apply LinearMap.ext
    intro v
    exact (ℝ ∙ u)ᗮ.reflection_reflection v
  · rw [he, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton hn, pow_one]
