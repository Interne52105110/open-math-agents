import OMAStatements.S_mo_39872
import Mathlib

/-!
A principal ideal domain is a unique factorization monoid by a Mathlib instance.
-/

theorem OMA.solution : type_of% @OMA.S_mo_39872.main := by
  intro R _ _ _
  infer_instance
