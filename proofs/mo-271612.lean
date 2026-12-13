import OMAStatements.S_mo_271612
import Mathlib

/-!
Apply rank-nullity three times and substitute the exactness identities.
-/

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_271612.main := by
  intro K A B C D E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g h i hf fg gh _ _ a b c _ _
  have x := f.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hf, finrank_bot, fg] at x
  have y := g.finrank_range_add_finrank_ker
  have z := h.finrank_range_add_finrank_ker
  rw [← gh] at z
  omega