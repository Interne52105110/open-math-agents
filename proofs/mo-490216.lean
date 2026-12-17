import OMAStatements.S_mo_490216
import Mathlib

/-!
Apply the extreme value theorem on the given compact set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_490216.main := by
  intro X _ s f hs hn hf
  exact hs.exists_isMaxOn hn hf
