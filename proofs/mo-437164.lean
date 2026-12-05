import OMAStatements.S_mo_437164
import Mathlib

/-!
This is the Jordan-Chevalley-Dunford decomposition from Mathlib, applied over the perfect field ℂ
to the finite-dimensional space Fin n → ℂ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_437164.main := by
  intro n f
  exact Module.End.exists_isNilpotent_isSemisimple (f := f)
