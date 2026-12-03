import OMAStatements.S_arxiv_1905_13114
import Mathlib

/-!
Write a = |z₁|², b = |z₂|² (not both zero) and c₁ = -2k₁ < 0, c₂ = -2k₂ < 0.
Substituting s = exp u, the left side becomes g u = a exp(u c₁) + b exp(u c₂), a continuous
strictly decreasing function of u. It takes a value ≥ 1 (make the positive term equal to 1)
and a value ≤ 1 (make both terms ≤ 1/2), so the intermediate value theorem gives a solution,
and strict monotonicity gives uniqueness (a positive t corresponds to u = log t).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_13114.main := by
  intro α β hα hαβ z hz
  have hlα : 0 < Real.log ‖α‖ := Real.log_pos hα
  have hlβ : 0 < Real.log ‖β‖ := Real.log_pos (lt_of_lt_of_le hα hαβ)
  have hc1 : -2 * OMA.S_arxiv_1905_13114.k₁ α β < 0 := by
    have : 0 < OMA.S_arxiv_1905_13114.k₁ α β := div_pos hlα (by linarith)
    linarith
  have hc2 : -2 * OMA.S_arxiv_1905_13114.k₂ α β < 0 := by
    have : 0 < OMA.S_arxiv_1905_13114.k₂ α β := div_pos hlβ (by linarith)
    linarith
  have ha0 : 0 ≤ ‖z.1‖ ^ 2 := by positivity
  have hb0 : 0 ≤ ‖z.2‖ ^ 2 := by positivity
  have hab : 0 < ‖z.1‖ ^ 2 ∨ 0 < ‖z.2‖ ^ 2 := by
    by_cases h1 : z.1 = 0
    · by_cases h2 : z.2 = 0
      · exact absurd (Prod.ext h1 h2) hz
      · exact Or.inr (pow_pos (norm_pos_iff.2 h2) 2)
    · exact Or.inl (pow_pos (norm_pos_iff.2 h1) 2)
  generalize ‖z.1‖ ^ 2 = a at ha0 hab ⊢
  generalize ‖z.2‖ ^ 2 = b at hb0 hab ⊢
  generalize -2 * OMA.S_arxiv_1905_13114.k₁ α β = c₁ at hc1 ⊢
  generalize -2 * OMA.S_arxiv_1905_13114.k₂ α β = c₂ at hc2 ⊢
  have hle : ∀ c : ℝ, 0 ≤ c → ∀ e : ℝ, e < 0 → ∀ u : ℝ,
      Real.log (2 * c + 1) / (-e) ≤ u → c * Real.exp (u * e) ≤ 1 / 2 := by
    intro c hc e he u hu
    rw [div_le_iff₀ (by linarith)] at hu
    have h2 : 2 * c + 1 ≤ Real.exp (u * -e) := (Real.log_le_iff_le_exp (by linarith)).1 hu
    have h3 : Real.exp (u * e) * Real.exp (u * -e) = 1 := by
      rw [← Real.exp_add]
      simp
    have h4 := Real.exp_pos (u * e)
    nlinarith [mul_nonneg h4.le (sub_nonneg.2 h2)]
  have hge : ∀ c : ℝ, 0 < c → ∀ e : ℝ, e < 0 → c * Real.exp (-Real.log c / e * e) = 1 := by
    intro c hc e he
    rw [div_mul_cancel₀ _ he.ne, Real.exp_neg, Real.exp_log hc, mul_inv_cancel₀ hc.ne']
  have hcont : Continuous (fun u : ℝ => a * Real.exp (u * c₁) + b * Real.exp (u * c₂)) := by
    fun_prop
  have hanti : ∀ v w : ℝ, v < w →
      a * Real.exp (w * c₁) + b * Real.exp (w * c₂) <
        a * Real.exp (v * c₁) + b * Real.exp (v * c₂) := by
    intro v w hvw
    have e1 : Real.exp (w * c₁) < Real.exp (v * c₁) :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_neg_right hvw hc1)
    have e2 : Real.exp (w * c₂) < Real.exp (v * c₂) :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_neg_right hvw hc2)
    rcases hab with h | h
    · have := mul_lt_mul_of_pos_left e1 h
      have := mul_le_mul_of_nonneg_left e2.le hb0
      linarith
    · have := mul_le_mul_of_nonneg_left e1.le ha0
      have := mul_lt_mul_of_pos_left e2 h
      linarith
  have hlow : ∃ u : ℝ, a * Real.exp (u * c₁) + b * Real.exp (u * c₂) ≤ 1 := by
    refine ⟨max (Real.log (2 * a + 1) / (-c₁)) (Real.log (2 * b + 1) / (-c₂)), ?_⟩
    have := hle a ha0 c₁ hc1 _
      (le_max_left (Real.log (2 * a + 1) / (-c₁)) (Real.log (2 * b + 1) / (-c₂)))
    have := hle b hb0 c₂ hc2 _
      (le_max_right (Real.log (2 * a + 1) / (-c₁)) (Real.log (2 * b + 1) / (-c₂)))
    linarith
  have hhigh : ∃ u : ℝ, 1 ≤ a * Real.exp (u * c₁) + b * Real.exp (u * c₂) := by
    rcases hab with h | h
    · refine ⟨-Real.log a / c₁, ?_⟩
      rw [hge a h c₁ hc1]
      have := mul_nonneg hb0 (Real.exp_pos (-Real.log a / c₁ * c₂)).le
      linarith
    · refine ⟨-Real.log b / c₂, ?_⟩
      rw [hge b h c₂ hc2]
      have := mul_nonneg ha0 (Real.exp_pos (-Real.log b / c₂ * c₁)).le
      linarith
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hcont hlow hhigh
  refine ⟨Real.exp u, ⟨Real.exp_pos u, ?_⟩, fun t ⟨ht, heqt⟩ => ?_⟩
  · rw [← Real.exp_mul, ← Real.exp_mul]
    exact hu
  · rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos ht] at heqt
    rcases lt_trichotomy (Real.log t) u with h | h | h
    · have := hanti _ _ h
      simp only at hu
      linarith
    · rw [← h, Real.exp_log ht]
    · have := hanti _ _ h
      simp only at hu
      linarith
