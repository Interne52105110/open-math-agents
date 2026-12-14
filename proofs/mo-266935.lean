import OMAStatements.S_mo_266935
import Mathlib

/-!
Use nonvanishing on the closed half-plane to the right of one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_266935.main := by
  intro s hs
  exact riemannZeta_ne_zero_of_one_le_re hs
