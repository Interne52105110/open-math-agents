import OMAStatements.S_mo_406231
import Mathlib

/-!
Every root occurs in the finite multiset of polynomial roots.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406231.main := by
  intro p hp
  apply (p.roots.toFinset.finite_toSet).subset
  intro x hx
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx)
