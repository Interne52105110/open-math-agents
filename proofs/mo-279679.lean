import OMAStatements.S_mo_279679
import Mathlib

/-!
Cauchy-Schwarz twice: the inner product of x with g is at most r times the norm of g, and,
writing x = c + (x - c), at most the inner product of c with g plus s times the norm of g.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hx hxc
  have hg := norm_nonneg g
  have h1 := real_inner_le_norm x g
  have h2 := real_inner_le_norm (x - c) g
  have h3 := inner_sub_left (𝕜 := ℝ) x c g
  have h4 := mul_le_mul_of_nonneg_right hx hg
  have h5 := mul_le_mul_of_nonneg_right hxc hg
  exact le_min (by linarith) (by linarith)
