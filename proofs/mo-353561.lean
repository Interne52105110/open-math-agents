import OMAStatements.S_mo_353561
import Mathlib

/-!
Use nilpotence and the center theorem for finite p-groups.
-/

theorem OMA.solution : type_of% @OMA.S_mo_353561.main := by
  intro G _ _ p _ h
  exact ⟨h.isNilpotent, fun _ => h.center_nontrivial⟩
