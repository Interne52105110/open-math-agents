import OMAStatements.S_mo_431768
import Mathlib

/-!
By the Cauchy–Schwarz inequality the inner product of two unit vectors is at most `1`, and the
entries are nonnegative, so each term is at most the corresponding entry. For a common unit
vector the inner product is `‖u‖ ^ 2 = 1`, and the last identity is `M i j * 1 * 1 = M i j`.
-/

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_431768.main := by
  intro E _ _ m n M hM
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h := real_inner_le_norm (x i) (y j)
    rw [hx i, hy j, mul_one] at h
    calc M i j * ⟪x i, y j⟫_ℝ ≤ M i j * 1 := mul_le_mul_of_nonneg_left h (hM i j)
      _ = M i j := mul_one _
  · intro u hu
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_one, mul_one]
