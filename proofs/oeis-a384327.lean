import OMAStatements.S_oeis_a384327
import Mathlib

/-!
Three finite computations, checked by kernel evaluation.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a384327.main :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
