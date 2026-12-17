import OMAStatements.S_mo_449300
import Mathlib

/-!
Use the cardinal inequality and transfer uncountability of the reals to the full set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_449300.main := by
  exact ⟨Cardinal.aleph0_lt_continuum, Set.not_countable_univ_iff.mpr inferInstance⟩
