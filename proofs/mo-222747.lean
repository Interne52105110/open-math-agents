import OMAStatements.S_mo_222747
import Mathlib

/-!
Apply the finite sum identity for the real exponential.
-/

theorem OMA.solution : type_of% @OMA.S_mo_222747.main := by
  intro ι s f
  exact Real.exp_sum s f
