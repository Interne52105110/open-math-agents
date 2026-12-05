import OMAStatements.S_mo_496151
import Mathlib

/-!
This is Cantor's theorem, available in Mathlib as `Function.cantor_surjective`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_496151.main := by
  intro α f
  exact Function.cantor_surjective f
