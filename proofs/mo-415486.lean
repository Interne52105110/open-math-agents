import OMAStatements.S_mo_415486
import Mathlib

/-!
Distributivity implies modularity by the standard lattice instance.
-/

theorem OMA.solution : type_of% @OMA.S_mo_415486.main := by
  intro L _
  infer_instance
