import OMAStatements.S_mo_103200
import Mathlib

/-! The statement fails: no natural number `y` satisfies `1 + y = 0`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103200.main) := by
  intro h
  obtain ⟨y, hy⟩ := h 1
  omega
