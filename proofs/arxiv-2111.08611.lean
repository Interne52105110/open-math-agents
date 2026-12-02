import OMAStatements.S_arxiv_2111_08611
import Mathlib

/-!
First: triangle inequality, then `(∑ ‖v i‖)² ≤ n ∑ ‖v i‖²`. Second: `‖a‖ ≤ ‖a + b‖ + ‖b‖`, hence
`‖a‖² ≤ 2 ‖a + b‖² + 2 ‖b‖²`. Third: expansion of `‖a - b‖²`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08611.main := by
  intro d n _ v a b
  refine ⟨?_, ?_, ?_⟩
  · calc ‖∑ i, v i‖ ^ 2 ≤ (∑ i, ‖v i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ i, ‖v i‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (n : ℝ) * ∑ i, ‖v i‖ ^ 2 := by simp
  · have h := norm_add_le (a + b) (-b)
    rw [add_neg_cancel_right, norm_neg] at h
    nlinarith [mul_self_le_mul_self (norm_nonneg a) h, sq_nonneg (‖a + b‖ - ‖b‖)]
  · rw [norm_sub_sq_real]
    ring
