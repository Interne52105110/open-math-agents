import OMAStatements.S_oeis_a171110
import Mathlib

/-!
The sequence is defined as a finite table whose last three entries are the stated values,
so the three equalities are closed computations on a list literal.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a171110.main := by
  refine ⟨?_, ?_, ?_⟩ <;> decide
