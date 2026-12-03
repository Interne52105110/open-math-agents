import OMAStatements.S_mo_264797
import Mathlib

/-!
Write `I` for the integral, with `0 ≤ I ≤ 1`. Then `-η ≤ -η (1 - I) ≤ 0` because `η ≥ 0`, and the
exponential is increasing.
-/

theorem OMA.solution : type_of% @OMA.S_mo_264797.main := by
  intro η x F g hη hlo hhi heq
  have h1 := mul_nonneg hη hlo
  have h2 := mul_nonneg hη (sub_nonneg.mpr hhi)
  rw [heq]
  constructor
  · apply Real.exp_le_exp.mpr
    linarith
  · rw [Real.exp_le_one_iff]
    linarith
