import OMAStatements.S_mo_312415
import Mathlib

/-!
The statement is false as formalised, because the bound is required for every real `X > 0`,
including `X` slightly above `1`, where `(log X) ^ 2` is tiny.
Given `c > 0`, take `X = 1 + ε` with `ε = 1 / (2 * (1 + c))`. Then `ε ≤ 1 / 2`, `c * ε ≤ 1 / 2`
and `log X ≤ ε`, so `X + c * (log X) ^ 2 ≤ 1 + 1 / 2 + 1 / 4 < 2`, while a natural number
`n ≥ X > 1` is at least `2`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312415.main) := by
  intro h
  obtain ⟨c, hc, hX⟩ := h 0 (Or.inl (by norm_num))
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = 1 / (2 * (1 + c)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; positivity
  have key : ε * (2 * (1 + c)) = 1 := by
    rw [hεd]
    exact one_div_mul_cancel (by positivity)
  have hcε0 : 0 ≤ c * ε := by positivity
  have hcε : c * ε ≤ 1 / 2 := by linarith
  have hε1 : ε ≤ 1 / 2 := by linarith
  obtain ⟨n, -, h1, h2⟩ := hX (1 + ε) (by linarith)
  have hlog1 : Real.log (1 + ε) ≤ ε := by
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ε by linarith)
    linarith
  have hlog0 : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
  have hsq : Real.log (1 + ε) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hlog0 hlog1 2
  have h4 : c * Real.log (1 + ε) ^ 2 ≤ c * ε ^ 2 := mul_le_mul_of_nonneg_left hsq hc.le
  have h5 : c * ε * ε ≤ 1 / 2 * (1 / 2) := mul_le_mul hcε hε1 hε.le (by norm_num)
  have h6 : c * ε ^ 2 = c * ε * ε := by ring
  have h7 : (1 : ℝ) < n := by linarith
  have h8 : 1 < n := by exact_mod_cast h7
  have h9 : (2 : ℝ) ≤ n := by exact_mod_cast h8
  linarith
