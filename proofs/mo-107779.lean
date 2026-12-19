import OMAStatements.S_mo_107779
import Mathlib

/-!
The fractional part has period one and takes values in the half-open unit interval.
-/

theorem OMA.solution : type_of% @OMA.S_mo_107779.main := by
  constructor
  · intro x
    dsimp
    rw [Int.fract_add_one]
  · intro x
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]
