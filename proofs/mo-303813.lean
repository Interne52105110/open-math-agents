import OMAStatements.S_mo_303813
import Mathlib

/-!
Every claim is a direct computation: P is the mean plus an exponentially damped deviation.
The integral identity uses linearity of the integral for a probability measure, the semigroup
law uses exp(-(s+t)) = exp(-s) exp(-t), and the derivative and limit come from those of exp(-u).
-/

open MeasureTheory in
open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_303813.main := by
  intro μ _
  have h1 : ∀ (F : ℝ → ℝ), Integrable F μ → ∀ t,
      ∫ x, OMA.S_mo_303813.P μ t F x ∂μ = ∫ x, F x ∂μ := by
    intro F hF t
    unfold OMA.S_mo_303813.P
    have hc : Integrable (fun _ : ℝ => ∫ y, F y ∂μ) μ := integrable_const _
    have hd : Integrable (fun x => Real.exp (-t) * (F x - ∫ y, F y ∂μ)) μ :=
      (hF.sub hc).const_mul _
    rw [integral_add hc hd, integral_const_mul, integral_sub hF hc]
    simp
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF s t x
    have e := h1 F hF t
    simp only [OMA.S_mo_303813.P] at e ⊢
    rw [e, neg_add, Real.exp_add]
    ring
  · intro F x
    unfold OMA.S_mo_303813.P
    rw [neg_zero, Real.exp_zero]
    ring
  · intro t x
    simp [OMA.S_mo_303813.P]
  · intro F _ hF0 t ht x
    have hm : 0 ≤ ∫ y, F y ∂μ := integral_nonneg hF0
    have hpos := Real.exp_pos (-t)
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    unfold OMA.S_mo_303813.P
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hm, mul_nonneg hpos.le (hF0 x)]
  · intro F x t
    unfold OMA.S_mo_303813.P OMA.S_mo_303813.correction
    have h : HasDerivAt (fun u => (∫ y, F y ∂μ) + Real.exp (-u) * (F x - ∫ y, F y ∂μ))
        (Real.exp (-t) * (-1) * (F x - ∫ y, F y ∂μ)) t :=
      ((hasDerivAt_neg t).exp.mul_const (F x - ∫ y, F y ∂μ)).const_add (∫ y, F y ∂μ)
    rw [show -(Real.exp (-t) * (F x - ∫ y, F y ∂μ))
      = Real.exp (-t) * (-1) * (F x - ∫ y, F y ∂μ) by ring]
    exact h
  · intro F x
    unfold OMA.S_mo_303813.correction
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (F x - ∫ y, F y ∂μ)
    rw [zero_mul] at h
    exact h
  · intro F t x
    unfold OMA.S_mo_303813.P OMA.S_mo_303813.correction
    rw [abs_eq_zero]
    ring
