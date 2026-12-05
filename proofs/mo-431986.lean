import OMAStatements.S_mo_431986
import Mathlib

/-!
This is the maximum modulus principle on a preconnected open set: the set of maximum points of
the norm is open and closed in the set, so the norm is constant on it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431986.main := by
  intro E F _ _ _ _ f U c hc ho hd hcU hm x hx
  exact Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hc ho hd hcU hm hx
