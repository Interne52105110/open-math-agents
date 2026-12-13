import OMAStatements.S_mo_104268
import Mathlib

/-!
Compare the characters at each element inside the cyclic subgroup it generates.
-/

theorem OMA.solution : type_of% @OMA.S_mo_104268.main := by
  intro G _ V W h
  funext g
  exact h (Subgroup.zpowers g) inferInstance g (Subgroup.mem_zpowers g)
