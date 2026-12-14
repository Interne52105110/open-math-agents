import OMAStatements.S_mo_203935
import Mathlib

/-!
Use the pairwise independent strong law with real scalar multiplication.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203935.main := by
  intro Ω _ μ _ X hi hp hd
  exact ProbabilityTheory.strong_law_ae X hi hp hd
