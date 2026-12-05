import OMAStatements.S_mo_392069
import Mathlib

/-!
Take `b` and `x` to be the first two vectors of the standard basis, and `A` the reflection in the
hyperplane orthogonal to `x`. It fixes `b`, which lies in that hyperplane, hence also `-b`, and it
sends `x` to `-x`. Finally `-x ≠ x` because the coordinate of `x` of index `1` is `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392069.main := by
  show ∃ (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (b x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      A (b : EuclideanSpace ℝ (Fin 4)) = (b : EuclideanSpace ℝ (Fin 4)) ∧
      A (-(b : EuclideanSpace ℝ (Fin 4))) = -(b : EuclideanSpace ℝ (Fin 4)) ∧
      A (x : EuclideanSpace ℝ (Fin 4)) = -(x : EuclideanSpace ℝ (Fin 4)) ∧
      -(x : EuclideanSpace ℝ (Fin 4)) ≠ (x : EuclideanSpace ℝ (Fin 4))
  have hbx : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ∈
      (ℝ ∙ (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [EuclideanSpace.inner_single_left]
  refine ⟨(ℝ ∙ (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection,
    ⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 1 1, by simp⟩, ?_, ?_, ?_, ?_⟩
  · exact Submodule.reflection_mem_subspace_eq_self hbx
  · rw [map_neg, Submodule.reflection_mem_subspace_eq_self hbx]
  · exact Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  · intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
    norm_num at h2
