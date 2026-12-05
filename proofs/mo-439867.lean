import OMAStatements.S_mo_439867
import Mathlib

/-!
A finite check: there are only 81 quadruples in Fin 3, so `decide` settles it.
Two edges of a triangle always share a vertex.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439867.main := by
  decide
