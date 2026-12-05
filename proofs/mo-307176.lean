import OMAStatements.S_mo_307176
import Mathlib

/-!
A finite computation over the 64 subsets of ZMod 6: the subgroups are {0}, {0,3}, {0,2,4}
and the whole group, so the two counts are 1 and 2. The kernel checks it directly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307176.main := by
  decide +kernel
