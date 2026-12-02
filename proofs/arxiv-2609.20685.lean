import OMAStatements.S_arxiv_2609_20685
import Mathlib

/-!
Triangle inequality term by term. Each inner product of two unit vectors has norm at most one
(Cauchy-Schwarz), the real weight `s i / (ω ^ 2 - s i ^ 2)` is nonnegative because
`0 ≤ s i < ω`, and it is at most `ω / (ω ^ 2 - s i ^ 2)` for the same reason.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20685.main := by
  intro N _ s ω hs hω u v hu hv
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hd : 0 < ω ^ 2 - s i ^ 2 := by nlinarith [hs i, hω i]
  have hw : 0 ≤ s i / (ω ^ 2 - s i ^ 2) := div_nonneg (hs i) hd.le
  have hin : ‖inner ℂ (u i) (v i)‖ ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (u i) (v i)
    rw [hu.1 i, hv.1 i, mul_one] at h
    exact h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  calc s i / (ω ^ 2 - s i ^ 2) * ‖inner ℂ (u i) (v i)‖
      ≤ s i / (ω ^ 2 - s i ^ 2) * 1 := mul_le_mul_of_nonneg_left hin hw
    _ = s i / (ω ^ 2 - s i ^ 2) := mul_one _
    _ ≤ ω / (ω ^ 2 - s i ^ 2) := div_le_div_of_nonneg_right (hω i).le hd.le
