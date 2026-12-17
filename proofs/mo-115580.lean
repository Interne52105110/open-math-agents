import OMAStatements.S_mo_115580
import Mathlib

/-!
Use monotonicity of the inclusive and strict prime counts.
-/

theorem OMA.solution : type_of% @OMA.S_mo_115580.main := by
  exact ⟨Nat.monotone_primeCounting, Nat.monotone_primeCounting'⟩
