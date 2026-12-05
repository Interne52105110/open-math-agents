import OMAStatements.S_mo_337585
import Mathlib

/-!
The transposition (0 1) is an involution of S₃ that does not commute with (1 2);
all three facts are decidable.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337585.main := by
  exact ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide, by decide, by decide⟩
