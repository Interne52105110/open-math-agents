import OMAStatements.S_mo_441587
import Mathlib

/-!
The positive exponential convention is the usual Fourier transform at the opposite frequency.
-/

open FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_441587.main := by
  intro f g hf hg ξ
  have eq (u : ℝ → ℂ) : OMA.S_mo_441587.fourier u ξ = 𝓕 u (-ξ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold OMA.S_mo_441587.fourier
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [eq, eq, eq]
  exact Real.fourier_mul_convolution_eq hf hg (-ξ)
