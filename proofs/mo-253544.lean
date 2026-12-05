import OMAStatements.S_mo_253544
import Mathlib

/-!
Special case b = 1, t = a of Mathlib's Fourier transform of the Gaussian,
`fourierIntegral_gaussian`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_253544.main := by
  intro a
  have h := fourierIntegral_gaussian (b := 1) (by simp) (a : ℂ)
  simp only [neg_mul, one_mul, div_one, mul_one] at h
  exact h
