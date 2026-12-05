import OMAStatements.S_mo_380144
import Mathlib

/-!
Cantor's theorem for injections, available in Mathlib as `Function.cantor_injective`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_380144.main := by
  intro α f
  exact Function.cantor_injective f
