import OMAStatements.S_oeis_a383922
import Mathlib

/-!
A finite computation, checked by kernel evaluation.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a383922.main := by
  decide +kernel
