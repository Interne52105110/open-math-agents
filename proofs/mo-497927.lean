import OMAStatements.S_mo_497927
import Mathlib

/-!
Apply the explicit Chebyshev bound at the given real argument.
-/

theorem OMA.solution : type_of% @OMA.S_mo_497927.main := by
  intro x hx
  exact Chebyshev.psi_le hx
