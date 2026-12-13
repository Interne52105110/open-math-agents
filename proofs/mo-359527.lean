import OMAStatements.S_mo_359527
import Mathlib

/-!
Apply the fundamental theorem of calculus at each moving endpoint.
The diagonal terms cancel, and uniqueness identifies the second derivative formula.
-/

open OMA.S_mo_359527 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_359527.main := by
  have hd (φ χ h : ℝ → ℝ) (b x : ℝ) (hf : Differentiable ℝ φ)
      (hg : Differentiable ℝ χ) (hh : Continuous h) :
      HasDerivAt (greenIntegral φ χ h b) (greenDerivIntegral φ χ h b x) x := by
    have hc := hf.continuous.mul hh
    have hk := hg.continuous.mul hh
    have h₁ := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 x) hc.stronglyMeasurable.stronglyMeasurableAtFilter
      (hc.continuousAt (x := x))
    have h₂ := intervalIntegral.integral_hasDerivAt_left
      (hk.intervalIntegrable x b) hk.stronglyMeasurable.stronglyMeasurableAtFilter
      (hk.continuousAt (x := x))
    convert! (((hg x).hasDerivAt.mul h₁).add ((hf x).hasDerivAt.mul h₂)) using 1
    unfold greenDerivIntegral
    simp only [Pi.mul_apply]
    ring
  refine ⟨hd, ?_⟩
  intro φ χ h u b z lam hf hg hh hu he x
  have H := hd φ χ h b x hf hg hh
  rw [show greenIntegral φ χ h b = fun y => u y / (z - lam) from funext he] at H
  exact H.unique ((hu x).hasDerivAt.div_const _)
