import OMAStatements.S_mo_389001
import Mathlib

/-!
The statement is false: the empty set is compact and has no element at all, hence no least one.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389001.main) := by
  intro h
  obtain ⟨r, hr, _⟩ := h ∅ isCompact_empty
  exact (Set.mem_empty_iff_false r).mp hr
