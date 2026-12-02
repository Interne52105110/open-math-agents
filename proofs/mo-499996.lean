import OMAStatements.S_mo_499996
import Mathlib

/-!
A derivation satisfies `D (a ^ p) = p • a ^ (p - 1) • D a`, and `p = 0` in `F`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_499996.main := by
  intro p _ F _ _ a b
  rw [map_add, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F p, zero_smul, add_zero]
