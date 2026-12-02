import OMAStatements.S_mo_358502
import Mathlib

/-!
This is the Mason-Stothers theorem of Mathlib (`Polynomial.abc`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_358502.main :=
  fun _ _ _ _ _ _ ha hb hc hab hsum => Polynomial.abc ha hb hc hab hsum
