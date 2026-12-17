import OMAStatements.S_mo_115747
import Mathlib

/-!
Apply variance additivity for independent square-integrable functions.
-/

open OMA.S_mo_115747 in
theorem OMA.solution : type_of% @OMA.S_mo_115747.main := by
  intro Ω _ μ X Y hx hy hi
  exact hi.variance_add hx hy
