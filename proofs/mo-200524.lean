import OMAStatements.S_mo_200524
import Mathlib

/-!
This is Mathlib's Möbius inversion formula ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq with
values in the integers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_200524.main := by
  intro f g
  exact ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := f) (g := g)
