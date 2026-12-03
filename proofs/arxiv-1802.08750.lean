import OMAStatements.S_arxiv_1802_08750
import Mathlib

/-!
For `x ≥ 0` and `|y| ≥ c₀` we have `√(x² + y²) ≤ x + |y|`, `A x ≤ B x` and `|y| / c₀ ≥ 1`, so
`1 + A √(x² + y²) ≤ (1 + B x) + A |y| (1 + B x) ≤ (A + 1 / c₀) (1 + B x) |y|`. Every value of the
ratio is therefore at most `A + 1 / c₀`, which is nonnegative, and so is the supremum.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08750.main := by
  intro A B c₀ hA hAB hB hc
  have hpos : 0 ≤ A + 1 / c₀ := add_nonneg hA (one_div_pos.mpr hc).le
  refine Real.sSup_le ?_ hpos
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  have hx' : 0 ≤ x := hx
  have hy' : c₀ ≤ |y| := hy
  show (1 + A * Real.sqrt (x ^ 2 + y ^ 2)) / ((1 + B * x) * |y|) ≤ A + 1 / c₀
  have hy0 : 0 < |y| := lt_of_lt_of_le hc hy'
  have hBx : 0 ≤ B * x := mul_nonneg hB.le hx'
  have hden : 0 < (1 + B * x) * |y| := mul_pos (by linarith) hy0
  have hsqrt : Real.sqrt (x ^ 2 + y ^ 2) ≤ x + |y| :=
    Real.sqrt_le_iff.mpr ⟨add_nonneg hx' (abs_nonneg y), by
      nlinarith [sq_abs y, mul_nonneg hx' (abs_nonneg y)]⟩
  have hk : 1 ≤ 1 / c₀ * |y| := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
    linarith
  have h1 : A * Real.sqrt (x ^ 2 + y ^ 2) ≤ A * (x + |y|) := mul_le_mul_of_nonneg_left hsqrt hA
  have h2 : A * x ≤ B * x := mul_le_mul_of_nonneg_right hAB hx'
  have h3 : 0 ≤ A * (B * x) * |y| := mul_nonneg (mul_nonneg hA hBx) (abs_nonneg y)
  have h4 : 1 + B * x ≤ 1 / c₀ * |y| * (1 + B * x) := le_mul_of_one_le_left (by linarith) hk
  rw [div_le_iff₀ hden]
  nlinarith [h1, h2, h3, h4]
