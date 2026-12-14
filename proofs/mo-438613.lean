import OMAStatements.S_mo_438613
import Mathlib

/-!
Both inner radicands are nonnegative. Squaring cancels each inner root.
-/

theorem OMA.solution : type_of% @OMA.S_mo_438613.main := by
  intro a b c
  have hab : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hbc : 0 ≤ b ^ 2 + c ^ 2 := by positivity
  rw [Real.sq_sqrt hab, Real.sq_sqrt hbc, add_assoc]
