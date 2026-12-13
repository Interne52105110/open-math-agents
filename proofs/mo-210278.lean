import OMAStatements.S_mo_210278
import Mathlib

/-!
The rectangle has only 273 pairs. Evaluate the filtered cardinality
directly by kernel reduction of the integer arithmetic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_210278.main := by
  decide +kernel
