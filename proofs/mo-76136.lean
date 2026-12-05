import OMAStatements.S_mo_76136
import Mathlib

/-!
This is the Mathlib Gaussian Fourier integral `fourierIntegral_gaussian` with `b = 1` and
`t = ω`; its hypothesis `0 < re 1` holds trivially.
-/

theorem OMA.solution : type_of% @OMA.S_mo_76136.main := by
  intro ω
  exact fourierIntegral_gaussian (b := 1) (by simp) ω
