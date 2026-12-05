import OMAStatements.S_mo_66226
import Mathlib

/-!
A finite check: 64 coefficient vectors and 8 points over ZMod 2, decided by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_66226.main := by
  decide +kernel
