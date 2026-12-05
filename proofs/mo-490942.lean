import OMAStatements.S_mo_490942
import Mathlib

/-!
This is Tonelli's theorem for the Lebesgue measure on ℝ, which is s-finite:
`MeasureTheory.lintegral_lintegral_swap` applies directly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_490942.main := by
  intro f hf
  exact MeasureTheory.lintegral_lintegral_swap hf
