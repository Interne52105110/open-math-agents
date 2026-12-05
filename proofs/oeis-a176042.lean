import OMAStatements.S_oeis_a176042
import Mathlib

/-!
A finite computation: the recursion for the number of multisets is unfolded on the numerals that
occur, each value being computed once.
-/

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a176042.main := by
  simp [OMA.S_oeis_a176042.a, OMA.S_oeis_a176042.cnt]
