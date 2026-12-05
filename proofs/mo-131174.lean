import OMAStatements.S_mo_131174
import Mathlib

/-!
A field is an integral domain, and Mathlib's `isCyclic_subgroup_units` says that a finite
subgroup of the units of an integral domain is cyclic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_131174.main := by
  intro K _ S _
  exact isCyclic_subgroup_units S
