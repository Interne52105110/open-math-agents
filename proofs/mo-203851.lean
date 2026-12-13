import OMAStatements.S_mo_203851
import Mathlib

/-!
Apply the functional equation at both reflected arguments.
Cross multiplication then cancels the shared product of zeta values.
-/

open Complex OMA.S_mo_203851 in
theorem OMA.solution : type_of% @OMA.S_mo_203851.main := by
  intro s hs ht hz hw hc
  have hr : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := by
    intro n h
    apply ht n
    linear_combination -h
  have h₁ := riemannZeta_one_sub hr (by
    intro h
    apply hs 0
    push_cast
    linear_combination -h)
  rw [sub_sub_cancel, show (Real.pi : ℂ) * (1 - s) / 2 =
    Real.pi / 2 - (Real.pi : ℂ) * s / 2 by ring, cos_pi_div_two_sub] at h₁
  have h₂ := riemannZeta_one_sub hs (by simpa using ht 0)
  have factor (t : ℂ) : 2 * (2 * (Real.pi : ℂ)) ^ (-t) =
      (2 : ℂ) ^ (1 - t) * (Real.pi : ℂ) ^ (-t) := by
    have h := mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ 2 by norm_num) Real.pi_pos.le (-t)
    rw [ofReal_ofNat] at h
    rw [h, sub_eq_add_neg, cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), cpow_one, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff hw]
    rw [factor, sub_sub_cancel, neg_sub] at h₁
    exact h₁.trans (by ring)
  · rw [div_eq_iff hz]
    rw [factor] at h₂
    exact h₂.trans (by ring)
  · have hn : Psi (1 - s) ≠ 0 := by
      unfold Psi
      exact mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl
        (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))))
        (Gamma_ne_zero hr)) (pow_ne_zero _ hw)
    rw [tan_eq_sin_div_cos, div_eq_div_iff hn hc]
    unfold Psi
    linear_combination riemannZeta (1 - s) / 2 * h₁ - riemannZeta s / 2 * h₂
