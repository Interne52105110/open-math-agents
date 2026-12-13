import OMAStatements.S_mo_381308
import Mathlib

/-!
Move each integer summand outside the floor. The square root
and its floor are monotone, while the integer summand grows strictly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  intro m n h
  change ⌊(m : ℝ) + Real.sqrt m⌋₊ < ⌊(n : ℝ) + Real.sqrt n⌋₊
  rw [add_comm (m : ℝ), add_comm (n : ℝ),
    Nat.floor_add_natCast (Real.sqrt_nonneg _) m,
    Nat.floor_add_natCast (Real.sqrt_nonneg _) n]
  exact add_lt_add_of_le_of_lt (Nat.floor_mono (Real.sqrt_le_sqrt
    (Nat.cast_le.mpr h.le))) h
