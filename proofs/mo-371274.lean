import OMAStatements.S_mo_371274
import Mathlib

/-!
Let Y = X + W and P = Y * B * Yᵀ. The goal is P * X + P * W = Y, i.e. P * Y = Y, and
P * Y = Y * (B * (Yᵀ * Y)) = Y * 1 = Y by associativity and the hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B h
  rw [eq_sub_iff_add_eq, ← Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, h,
    Matrix.mul_one]
