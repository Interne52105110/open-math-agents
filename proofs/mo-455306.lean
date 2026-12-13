import OMAStatements.S_mo_455306
import Mathlib

/-!
The derivative has geometric coefficients. Multiplication by the linear factor cancels adjacent terms.
-/

open OMA.S_mo_455306 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_455306.main := by
  constructor
  · intro R _ c x y z
    unfold multFGL
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  intro c
  have h (k : ℕ) : coeff k (derivative ℚ (formalLog c)) = (-c) ^ k := by
    rw [coeff_derivative, formalLog, coeff_mk, if_neg (Nat.succ_ne_zero k),
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (by positivity)]
  refine ⟨h, ?_⟩
  rw [add_mul, one_mul, mul_assoc]
  ext n
  rw [map_add, h, coeff_C_mul, coeff_one]
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, h, pow_succ, if_neg (Nat.succ_ne_zero k)]
    ring
