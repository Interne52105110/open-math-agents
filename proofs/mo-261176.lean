import OMAStatements.S_mo_261176
import Mathlib

/-!
This is the monotone convergence theorem of Mathlib, `lintegral_iSup`, for
Lebesgue measure on the real line.
-/

theorem OMA.solution : type_of% @OMA.S_mo_261176.main := by
  intro f hf hm
  exact MeasureTheory.lintegral_iSup hf hm
