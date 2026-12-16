import OMAStatements.S_mo_468393
import Mathlib

/-!
Test the zero-variable case at degree three.
The positive dimension premise is then impossible.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468393.main) := by
  intro h
  have e := (h 0 3).mp (by intro h0; omega)
  norm_num at e
