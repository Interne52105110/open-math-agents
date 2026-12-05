import OMAStatements.S_oeis_a327910
import Mathlib

/-!
Every row is a finite computation: the indicator only tests the primality of odd numbers up to
`23`, which the kernel decides by evaluation.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a327910.main := by
  decide +kernel
