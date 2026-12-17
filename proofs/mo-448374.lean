import OMAStatements.S_mo_448374
import Mathlib

/-!
Use compactness of closed sets in the compact ambient space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_448374.main := by
  intro X _ _ s hs
  exact hs.isCompact
