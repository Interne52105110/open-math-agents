import OMAStatements.S_mo_242219
import Mathlib

/-!
A finite computation: among the 16 Boolean functions of two Boolean inputs exactly six
are monotone (the two constants, the two projections, and, or). The kernel checks it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_242219.main := by
  decide +kernel
