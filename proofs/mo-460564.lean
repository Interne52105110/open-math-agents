import OMAStatements.S_mo_460564
import Mathlib

/-! Hilbert's basis theorem: Mathlib has the instance for polynomial rings in finitely many variables
over a Noetherian ring. -/

theorem OMA.solution : type_of% @OMA.S_mo_460564.main := by
  intro n
  infer_instance
