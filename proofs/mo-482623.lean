import OMAStatements.S_mo_482623
import Mathlib

/-!
The Moebius function is nonzero exactly at the squarefree numbers: this is in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_482623.main := by
  intro n
  exact ArithmeticFunction.moebius_ne_zero_iff_squarefree
