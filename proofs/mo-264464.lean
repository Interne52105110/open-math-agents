import OMAStatements.S_mo_264464
import Mathlib

/-!
Apply nonvanishing in the closed half-plane with the pole excluded.
-/

theorem OMA.solution : type_of% @OMA.S_mo_264464.main := by
  intro N _ χ s h hs
  exact χ.LFunction_ne_zero_of_one_le_re h hs
