import OMAStatements.S_mo_316910
import Mathlib

/-!
Use conjugation invariance of the character of a finite dimensional representation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316910.main := by
  intro k G _ _ V g h
  exact V.char_conj g h
