import OMAStatements.S_mo_446424
import Mathlib

/-!
A finite check: among 1, ..., 100 the squares modulo 101 lying in 1..4 come only from
1, 2, 99 and 100. The kernel evaluates the filter directly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_446424.main := by
  decide +kernel
