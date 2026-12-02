import OMAStatements.S_arxiv_2408_00519
import Mathlib

/-!
Multiplying the hypothesis by `α² / 4 > 0` gives `x² - ν x - α² / 4 ≤ 0`, that is
`(2 x - ν)² ≤ ν² + α² = s²` with `s = sqrt (ν² + α²) ≥ 0`. Hence `-s ≤ 2 x - ν ≤ s`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_00519.main := by
  intro α ν x hα h
  have hα2 : 0 < α ^ 2 := by positivity
  have e : x ^ 2 - ν * x - α ^ 2 / 4
      = (α ^ 2 / 4) * (4 * x ^ 2 / α ^ 2 - 4 * ν * x / α ^ 2 - 1) := by
    linear_combination (-(x ^ 2 - ν * x)) * (mul_inv_cancel₀ hα2.ne')
  have h1 : x ^ 2 - ν * x - α ^ 2 / 4 ≤ 0 := by
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  have hs0 : 0 ≤ Real.sqrt (ν ^ 2 + α ^ 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (ν ^ 2 + α ^ 2) ^ 2 = ν ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : (2 * x - ν) ^ 2 ≤ Real.sqrt (ν ^ 2 + α ^ 2) ^ 2 := by
    rw [hs2]
    nlinarith [h1]
  obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' h2 hs0
  constructor <;> linarith
