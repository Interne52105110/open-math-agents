import OMAStatements.S_mo_308678
import Mathlib

/-!
This is Sylow's third theorem in its general form, available in Mathlib as
`card_sylow_modEq_one`: when the number of Sylow p-subgroups is finite, it is 1 mod p.
-/

theorem OMA.solution : type_of% @OMA.S_mo_308678.main := by
  intro G _ p _ _
  exact card_sylow_modEq_one p G
