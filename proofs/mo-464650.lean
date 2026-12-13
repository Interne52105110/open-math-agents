import OMAStatements.S_mo_464650
import Mathlib

/-!
Evaluate the kernel condition coordinatewise. Each quotient kills exactly its defining subgroup.
-/

open OMA.S_mo_464650 in
theorem OMA.solution : type_of% @OMA.S_mo_464650.main := by
  intro A _ a
  rw [AddMonoidHom.mem_ker, funext_iff]
  apply forall_congr'
  intro n
  exact QuotientAddGroup.eq_zero_iff a
