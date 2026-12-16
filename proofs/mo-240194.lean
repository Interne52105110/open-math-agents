import OMAStatements.S_mo_240194
import Mathlib

/-!
Use a smooth half-turn constant near either end of the interval.
Harmonic spinors are constant, so the Cauchy data form the diagonal.
The two negative real factors each contribute pi to the index.
-/

open OMA.S_mo_240194 in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_240194.main := by
  let g : ℝ → ℂ := fun x =>
    Complex.exp (↑(Real.smoothTransition (2*x - 1/2) * Real.pi) * Complex.I)
  have hl : ∀ x ≤ (1/4 : ℝ), g x = 1 := by
    intro x hx
    unfold g
    rw [Real.smoothTransition.zero_of_nonpos (show 2*x - 1/2 ≤ 0 by linarith)]
    simp
  have hr : ∀ x ≥ (3/4 : ℝ), g x = -1 := by
    intro x hx
    unfold g
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 2*x - 1/2 by linarith)]
    rw [one_mul, Complex.exp_pi_mul_I]
  have h0 := hl 0 (by norm_num)
  have h1 := hr 1 (by norm_num)
  refine ⟨g, -1, 1, 1, ?_, ?_, ?_, by simp, norm_one, norm_one, ?_, ?_, ?_⟩
  · have hs : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (2*x - 1/2)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 2*x - 1/2))
    have hc : ContDiff ℝ ∞ (fun x : ℝ =>
        (↑(Real.smoothTransition (2*x - 1/2) * Real.pi) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hs.mul contDiff_const)
    unfold g
    exact (hc.mul contDiff_const).cexp
  · intro x
    simp [g, Complex.norm_exp]
  · refine ⟨1/4, by norm_num, by norm_num, fun x hx => (hl x hx.2).trans h0.symm, ?_⟩
    intro x hx
    exact (hr x (by linarith [hx.1])).trans h1.symm
  · rintro ⟨a,b⟩
    constructor
    · intro he
      have ha := congrArg Prod.fst he
      simp [graphProjection] at ha
      have hb : b = a := by linear_combination 2 * ha
      subst b
      exact ⟨fun _ => a, contDiff_const, fun x _ => by simp [intervalDirac], rfl⟩
    · rintro ⟨f, hf, hz, he⟩
      have hc : f 1 = f 0 := by
        refine constant_of_has_deriv_right_zero (a := 0) (b := 1)
          hf.continuous.continuousOn ?_ 1 (by simp)
        intro x hx
        have hd := (hf.differentiable (by simp) x).hasDerivAt
        have hzero := (mul_eq_zero.mp (hz x (Set.Ico_subset_Icc_self hx))).resolve_left
          Complex.I_ne_zero
        rw [hzero] at hd
        exact hd.hasDerivWithinAt
      rw [← he, hc]
      apply Prod.ext <;> simp [graphProjection]
  · intro v
    apply Prod.ext <;> simp [graphProjection, boundaryAction, h0, h1]
    ring
  · simp [tripleIndex, Complex.arg_neg_one]
