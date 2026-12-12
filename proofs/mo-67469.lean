import OMAStatements.S_mo_67469
import Mathlib

/-!
Centralizing generators suffices for their closure and is equivalent to centralizing each singleton.
-/

theorem OMA.solution : type_of% @OMA.S_mo_67469.main := by
  intro G _ S
  rw [Subgroup.centralizer_closure]
  exact ⟨rfl, Subgroup.centralizer_eq_iInf S⟩
