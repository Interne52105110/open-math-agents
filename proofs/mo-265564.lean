import OMAStatements.S_mo_265564
import Mathlib

/-!
Mathlib already has the instance: the ring of integers of a number field is the integral closure
of `ℤ` in `K`, hence a Dedekind domain.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265564.main := by
  intro K _ _
  infer_instance
