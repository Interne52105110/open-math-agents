import OMAStatements.S_mo_133430
import Mathlib

/-!
Extract the two fields of the tree hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_133430.main := by
  intro V G h
  exact ⟨h.1, h.2⟩
