import OMAStatements.S_mo_426736
import Mathlib

/-!
The real line is preconnected, so its continuous image in a discrete space is a singleton.
-/

theorem OMA.solution : type_of% @OMA.S_mo_426736.main := by
  intro A _ _ f hf x y
  exact PreconnectedSpace.constant inferInstance hf
