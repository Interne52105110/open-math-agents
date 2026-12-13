import OMAStatements.S_mo_429024
import Mathlib

/-!
Move each adjoint across the inner product. The diagonal is a sum
of squares, and an eigenvector has positive squared norm.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429024.main := by
  intro H _ _ m X Y h L
  have form (u v : H) :
      inner ℝ u (L v) = ∑ i, inner ℝ (X i u) (X i v) := by
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, inner_sum, h]
  have diag (u : H) : inner ℝ (L u) u = ∑ i, ‖X i u‖ ^ 2 := by
    rw [real_inner_comm, form]
    simp only [real_inner_self_eq_norm_sq]
  have pos (u : H) : 0 ≤ inner ℝ (L u) u := by
    rw [diag]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, fun u => ⟨diag u, pos u⟩, ?_⟩
  · intro u v
    rw [real_inner_comm, form, form]
    exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  · intro lam u hu he
    have hp := pos u
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq] at hp
    exact nonneg_of_mul_nonneg_left hp (pow_pos (norm_pos_iff.mpr hu) 2)
