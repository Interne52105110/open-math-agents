import OMAStatements.S_arxiv_2311_04110
import Mathlib

/-!
A primitive seventh root of unity `ζ` is nonzero, different from `1` and satisfies `ζ ^ 7 = 1`,
hence `ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0`. For any `w` with `ζ * w = 1`, the
cubic expression in `ζ + w` is `w ^ 3` times that sum plus a multiple of `ζ * w - 1`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04110.main := by
  intro ζ hζ
  have h0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have h1 : ζ ≠ 1 := hζ.ne_one (by norm_num)
  have h7 : ζ ^ 7 = 1 := hζ.pow_eq_one
  have hsum : ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hprod : (ζ - 1) * (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by
      linear_combination h7
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd (sub_eq_zero.mp h) h1
    · exact h
  have key : ∀ w : ℂ, ζ * w = 1 →
      (ζ + w) ^ 3 + (ζ + w) ^ 2 - 2 * (ζ + w) - 1 = 0 := by
    intro w hw
    linear_combination w ^ 3 * hsum +
      (3 * (ζ + w) + 2 -
        ((ζ ^ 3 + ζ ^ 2 + ζ + 1) * (ζ ^ 2 * w ^ 2 + ζ * w + 1) + w * (ζ * w + 1) + w ^ 2)) * hw
  exact key ζ⁻¹ (mul_inv_cancel₀ h0)
