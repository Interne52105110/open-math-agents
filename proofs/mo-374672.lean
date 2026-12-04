import OMAStatements.S_mo_374672
import Mathlib

/-!
The statement is false: the hypothesis `|a - 1| ≤ M / R` does not keep `a` away from `0`.
Given `F`, take `R = 1`, `M = 1` and `a = 1 / (F 1 + 2)`. Then `|a - 1| ≤ 1`, while
`|1 / a - 1| = F 1 + 1 > F 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374672.main) := by
  rintro ⟨F, -, -, hF0, hF⟩
  have h0 := hF0 1
  have ha : (0 : ℝ) < 1 / (F 1 + 2) := by positivity
  have ha1 : 1 / (F 1 + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hyp : |1 / (F 1 + 2) - 1| ≤ 1 / 1 := by
    rw [div_one, abs_le]
    constructor <;> linarith
  have h := hF 1 (1 / (F 1 + 2)) 1 one_pos ha zero_le_one hyp
  have e : (1 : ℝ) / (1 ^ 2 * (1 / (F 1 + 2))) - 1 / 1 ^ 2 = F 1 + 1 := by
    rw [one_pow, one_mul, one_div_one_div, div_one]
    ring
  rw [e, one_pow, div_one, abs_of_nonneg (by linarith)] at h
  linarith
