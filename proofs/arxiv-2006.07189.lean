import OMAStatements.S_arxiv_2006_07189
import Mathlib

/-!
With s = x₁ + x₂ and d = x₂ - x₁, cos (π x₁) - cos (π x₂) = 2 sin (π s / 2) sin (π d / 2).
Jordan's inequality (2/π) y ≤ sin y on [0, π/2] gives sin (π d / 2) ≥ d, and
sin (π s / 2) ≥ s when s ≤ 1, sin (π s / 2) = sin (π (2 - s) / 2) ≥ 2 - s when s > 1.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_07189.main := by
  intro x₁ x₂ h₁ h₁₂ h₂
  dsimp only
  have hπ := Real.pi_pos
  have key : Real.cos (Real.pi * x₁) - Real.cos (Real.pi * x₂)
      = 2 * Real.sin (Real.pi * (x₁ + x₂) / 2) * Real.sin (Real.pi * (x₂ - x₁) / 2) := by
    have e1 : (Real.pi * x₁ + Real.pi * x₂) / 2 = Real.pi * (x₁ + x₂) / 2 := by ring
    have e2 : (Real.pi * x₁ - Real.pi * x₂) / 2 = -(Real.pi * (x₂ - x₁) / 2) := by ring
    rw [Real.cos_sub_cos, e1, e2, Real.sin_neg]
    ring
  have hd0 : 0 ≤ x₂ - x₁ := by linarith
  have hd : x₂ - x₁ ≤ Real.sin (Real.pi * (x₂ - x₁) / 2) := by
    have h := Real.mul_le_sin (x := Real.pi * (x₂ - x₁) / 2)
      (by nlinarith [mul_nonneg hπ.le hd0])
      (by nlinarith [mul_nonneg hπ.le (show (0:ℝ) ≤ 1 - (x₂ - x₁) by linarith)])
    have h' : 2 / Real.pi * (Real.pi * (x₂ - x₁) / 2) = x₂ - x₁ := by
      linear_combination (x₂ - x₁) * mul_inv_cancel₀ hπ.ne'
    rw [h'] at h
    exact h
  have hc0 : 0 ≤ Real.sqrt 2 / Real.pi ^ 2 := by positivity
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have hsin : x₁ + x₂ ≤ Real.sin (Real.pi * (x₁ + x₂) / 2) := by
      have h := Real.mul_le_sin (x := Real.pi * (x₁ + x₂) / 2)
        (by nlinarith [mul_nonneg hπ.le (show (0:ℝ) ≤ x₁ + x₂ by linarith)])
        (by nlinarith [mul_nonneg hπ.le (show (0:ℝ) ≤ 1 - (x₁ + x₂) by linarith)])
      have h' : 2 / Real.pi * (Real.pi * (x₁ + x₂) / 2) = x₁ + x₂ := by
        linear_combination (x₁ + x₂) * mul_inv_cancel₀ hπ.ne'
      rw [h'] at h
      exact h
    have h3 : (x₁ + x₂) * (x₂ - x₁) ≤
        Real.sin (Real.pi * (x₁ + x₂) / 2) * Real.sin (Real.pi * (x₂ - x₁) / 2) :=
      mul_le_mul hsin hd hd0 (le_trans (by linarith) hsin)
    have hc : Real.sqrt 2 / (8 * Real.pi ^ 2) = Real.sqrt 2 / Real.pi ^ 2 / 8 := by ring
    rw [key, hc]
    nlinarith [mul_le_mul_of_nonneg_left h3 hc0,
      mul_nonneg hc0 (mul_nonneg hd0 (show (0:ℝ) ≤ x₁ + x₂ by linarith))]
  · have hsin : 2 - (x₁ + x₂) ≤ Real.sin (Real.pi * (x₁ + x₂) / 2) := by
      have h := Real.mul_le_sin (x := Real.pi * (2 - (x₁ + x₂)) / 2)
        (by nlinarith [mul_nonneg hπ.le (show (0:ℝ) ≤ 2 - (x₁ + x₂) by linarith)])
        (by nlinarith [mul_nonneg hπ.le (show (0:ℝ) ≤ (x₁ + x₂) - 1 by linarith)])
      have h' : 2 / Real.pi * (Real.pi * (2 - (x₁ + x₂)) / 2) = 2 - (x₁ + x₂) := by
        linear_combination (2 - (x₁ + x₂)) * mul_inv_cancel₀ hπ.ne'
      have h'' : Real.pi * (2 - (x₁ + x₂)) / 2 = Real.pi - Real.pi * (x₁ + x₂) / 2 := by ring
      rw [h', h'', Real.sin_pi_sub] at h
      exact h
    have h3 : (2 - (x₁ + x₂)) * (x₂ - x₁) ≤
        Real.sin (Real.pi * (x₁ + x₂) / 2) * Real.sin (Real.pi * (x₂ - x₁) / 2) :=
      mul_le_mul hsin hd hd0 (le_trans (by linarith) hsin)
    have hc : Real.sqrt 2 / (2 * Real.pi ^ 2) = Real.sqrt 2 / Real.pi ^ 2 / 2 := by ring
    rw [key, hc]
    nlinarith [mul_le_mul_of_nonneg_left h3 hc0,
      mul_nonneg hc0 (mul_nonneg hd0 (show (0:ℝ) ≤ 2 - (x₁ + x₂) by linarith))]
