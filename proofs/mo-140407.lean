import OMAStatements.S_mo_140407
import Mathlib

/-!
The admissible set contains the ratio of the zero function, so it suffices to bound it above.
Since `t * exp (-eta * t) ≤ 1 / eta`, the numerator is at most the integral `A` of
`exp (-(lam/2) h^2) / eta` (or is zero when not integrable). The Lipschitz bound gives
`eta * u h ≤ eta * L * (2 h^2 + 2 hstar^2 + 1)`, so the denominator integrand dominates an explicit
Gaussian whose integral `D0` is positive; hence the denominator is zero or at least `D0`, and every
ratio is at most `A / D0`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_140407.main := by
  intro lam eta hstar L hlam heta S
  have hL : (0 : ℝ) ≤ L := L.2
  have hb : 0 < lam / 2 + 2 * (eta * L) := by positivity
  have hG : Integrable (fun h : ℝ => Real.exp (-(lam / 2 * h ^ 2))) := by
    have := integrable_exp_neg_mul_sq (b := lam / 2) (by positivity)
    simp only [neg_mul] at this
    exact this
  have hAint : Integrable (fun h : ℝ => 1 / eta * Real.exp (-(lam / 2 * h ^ 2))) :=
    hG.const_mul (1 / eta)
  have hA : 0 ≤ ∫ h : ℝ, 1 / eta * Real.exp (-(lam / 2 * h ^ 2)) :=
    integral_nonneg (fun h => by positivity)
  have hD0int : Integrable (fun h : ℝ => Real.exp (-(lam / 2 + 2 * (eta * L)) * h ^ 2) *
      Real.exp (-(eta * L * (1 + 2 * hstar ^ 2)))) :=
    (integrable_exp_neg_mul_sq hb).mul_const _
  have hD0 : 0 < ∫ h : ℝ, Real.exp (-(lam / 2 + 2 * (eta * L)) * h ^ 2) *
      Real.exp (-(eta * L * (1 + 2 * hstar ^ 2))) := by
    rw [integral_mul_const, integral_gaussian]
    have : 0 < Real.sqrt (Real.pi / (lam / 2 + 2 * (eta * L))) :=
      Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
    positivity
  apply isLUB_csSup
  · exact ⟨_, fun _ => 0, rfl, LipschitzWith.const' 0, rfl⟩
  · refine ⟨(∫ h : ℝ, 1 / eta * Real.exp (-(lam / 2 * h ^ 2))) /
      (∫ h : ℝ, Real.exp (-(lam / 2 + 2 * (eta * L)) * h ^ 2) *
        Real.exp (-(eta * L * (1 + 2 * hstar ^ 2)))), ?_⟩
    rintro r ⟨u, hu0, hu, rfl⟩
    unfold OMA.S_mo_140407.delta
    have hlip : ∀ h, u h ≤ L * |h - hstar| := by
      intro h
      have := hu.dist_le_mul h hstar
      rw [Real.dist_eq, Real.dist_eq, hu0, sub_zero] at this
      exact (abs_le.mp this).2
    have hlow : ∀ h : ℝ, Real.exp (-(lam / 2 + 2 * (eta * L)) * h ^ 2) *
        Real.exp (-(eta * L * (1 + 2 * hstar ^ 2))) ≤
        Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)) := by
      intro h
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := hlip h
      have h2 : |h - hstar| ≤ 2 * h ^ 2 + 2 * hstar ^ 2 + 1 := by
        nlinarith [sq_abs (h - hstar), sq_nonneg (|h - hstar| - 1), sq_nonneg (h + hstar)]
      have h3 : eta * u h ≤ eta * (L * (2 * h ^ 2 + 2 * hstar ^ 2 + 1)) := by
        apply mul_le_mul_of_nonneg_left _ heta.le
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hL)
      nlinarith
    have hup : ∀ h : ℝ, u h * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)) ≤
        1 / eta * Real.exp (-(lam / 2 * h ^ 2)) := by
      intro h
      have e1 := Real.add_one_le_exp (eta * u h)
      have e2 : Real.exp (eta * u h) * Real.exp (-(eta * u h)) = 1 := by
        rw [← Real.exp_add]; simp
      have e3 : 0 < Real.exp (-(eta * u h)) := Real.exp_pos _
      have e4 : eta * (u h * Real.exp (-(eta * u h))) ≤ 1 := by nlinarith
      have e5 : u h * Real.exp (-(eta * u h)) ≤ 1 / eta := by
        rw [le_div_iff₀ heta]; linarith
      exact mul_le_mul_of_nonneg_right e5 (Real.exp_pos _).le
    have hN : (∫ h : ℝ, u h * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))) ≤
        ∫ h : ℝ, 1 / eta * Real.exp (-(lam / 2 * h ^ 2)) := by
      by_cases hi : Integrable (fun h : ℝ =>
          u h * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)))
      · exact integral_mono hi hAint hup
      · rw [integral_undef hi]; exact hA
    by_cases hi : Integrable (fun h : ℝ => Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)))
    · have hDn := integral_mono hD0int hi hlow
      have hDpos := lt_of_lt_of_le hD0 hDn
      rw [div_le_div_iff₀ hDpos hD0]
      nlinarith [mul_le_mul_of_nonneg_right hN hD0.le, mul_le_mul_of_nonneg_left hDn hA]
    · rw [integral_undef hi, div_zero]
      exact div_nonneg hA hD0.le
