import OMAStatements.S_mo_145481
import Mathlib

/-!
Apply the maximum modulus principle on the bounded set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145481.main := by
  intro f U hb hn hd
  exact Complex.exists_mem_frontier_isMaxOn_norm hb hn hd
