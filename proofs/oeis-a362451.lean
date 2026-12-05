import OMAStatements.S_oeis_a362451
import Mathlib

/-!
A finite computation: the divisor sums of `1, ..., 160` and forty rounds of absolute differences
are evaluated by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a362451.main := by
  decide +kernel
