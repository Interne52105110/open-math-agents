import OMAStatements.S_mo_283719
import Mathlib

/-!
Apply irreducibility of the minimal polynomial to the integral element.
-/

theorem OMA.solution : type_of% @OMA.S_mo_283719.main := by
  intro A B _ _ _ _ x hx
  exact minpoly.irreducible hx
