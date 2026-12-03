import OMAStatements.S_arxiv_2010_00648
import Mathlib

/-!
For `s, c > 0` and `0 ≤ 1 - a + log c`, the bound `exp u ≥ u + 1` at `u = s y - a + log c` gives
`c exp (s y - a) ≥ s y + (1 - a + log c) ≥ s y`, that is `y ≤ (c / s) exp (s y - a)`. The first
inequality is the case `s = B`, `c = K B / 2`, `a = A`; the second is `s = c = k B`, `a = k A`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00648.main := by
  intro A B K k hA hB hK₁ hK₂ hk₁ hk₂ h₁ h₂ y _
  have hK : 0 < K := by linarith
  have hB0 : 0 < B := lt_trans (by positivity) hB
  have hk : 0 < k := by linarith
  have hBne : B ≠ 0 := hB0.ne'
  have key : ∀ s c a x : ℝ, 0 < s → 0 < c → 0 ≤ 1 - a + Real.log c →
      x ≤ c / s * Real.exp (s * x - a) := by
    intro s c a x hs hc h
    have h1 : s * x - a + Real.log c + 1 ≤ Real.exp (s * x - a + Real.log c) :=
      Real.add_one_le_exp _
    rw [Real.exp_add, Real.exp_log hc] at h1
    have h2 : s * x ≤ Real.exp (s * x - a) * c := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  refine ⟨?_, ?_⟩
  · have h3 := key B (K * B / 2) A y hB0 (by positivity) h₁
    have e1 : K * B / 2 / B = K / 2 := by
      rw [div_div, mul_comm 2 B, ← div_div, mul_div_cancel_right₀ K hBne]
    have e2 : B * y - A = -(A - B * y) := by ring
    rw [e1, e2] at h3
    exact h3
  · have h3 := key (k * B) (k * B) (k * A) y (by positivity) (by positivity) h₂
    have e1 : k * B / (k * B) = 1 := div_self (by positivity)
    have e2 : k * B * y - k * A = -k * (A - B * y) := by ring
    rw [e1, e2, one_mul] at h3
    exact h3
