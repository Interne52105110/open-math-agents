import OMAStatements.S_mo_476334
import Mathlib

/-!
The sum is the value at `n` of `μ * ζ = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_476334.main := by
  intro n hn
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply_ne (by omega)]
