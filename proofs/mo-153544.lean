import OMAStatements.S_mo_153544
import Mathlib

/-!
Unpack the Noetherian module condition on the ring as a module over itself.
-/

theorem OMA.solution : type_of% @OMA.S_mo_153544.main := by
  intro R _
  exact isNoetherianRing_iff_ideal_fg R
