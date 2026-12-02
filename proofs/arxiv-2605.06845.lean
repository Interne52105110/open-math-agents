import OMAStatements.S_arxiv_2605_06845
import Mathlib

/-!
From `exp (1 / M) ≤ x` we get `1 ≤ M log x`. If `y (M log x) < x` then `y < x`, hence
`log y < log x` and `M y log y < M y log x < x`, contradicting the hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main := by
  intro x y M _ hy hM hxy hexp
  have hlogx : 1 / M ≤ Real.log x := by
    have h0 := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h0
  have hML : 1 ≤ M * Real.log x := by
    have h0 := mul_le_mul_of_nonneg_left hlogx hM.le
    rwa [mul_one_div_cancel hM.ne'] at h0
  have hMLpos : 0 < M * Real.log x := by linarith
  rw [div_le_iff₀ hMLpos]
  by_contra hcon
  have hcon' : y * (M * Real.log x) < x := not_le.mp hcon
  have hyx : y < x := by
    nlinarith [mul_le_mul_of_nonneg_left hML hy.le]
  have hlt : Real.log y < Real.log x := Real.log_lt_log hy hyx
  have h1 : M * y * Real.log y < M * y * Real.log x :=
    mul_lt_mul_of_pos_left hlt (mul_pos hM hy)
  nlinarith [h1, hcon', hxy]
