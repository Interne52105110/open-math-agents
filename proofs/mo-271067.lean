import OMAStatements.S_mo_271067
import Mathlib

/-!
Specialize the cycle type criterion for conjugacy to the finite index set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_271067.main := by
  intro n σ τ
  exact Equiv.Perm.isConj_iff_cycleType_eq
