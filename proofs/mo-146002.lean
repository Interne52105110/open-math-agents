import OMAStatements.S_mo_146002
import Mathlib

/-!
Symmetry is the defining membership condition for this subalgebra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_146002.main := by
  intro σ R _ p
  exact Iff.rfl
