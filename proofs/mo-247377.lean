import OMAStatements.S_mo_247377
import Mathlib

/-!
Iterating successor adds the iteration count. Iterating doubling multiplies
by a power of two, and both factors of the diagonal expression increase.
-/

open OMA.S_mo_247377 in
theorem OMA.solution : type_of% @OMA.S_mo_247377.main := by
  have a (n x : ℕ) : fFin n x = x + n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change f0^[n + 1] x = _
      rw [Function.iterate_succ_apply']
      exact congrArg Nat.succ ih
  have b (x : ℕ) : fOmega x = 2 * x := by rw [fOmega, a, two_mul]
  have c (n x : ℕ) : fOmegaAdd n x = 2 ^ n * x := by
    induction n with
    | zero => simp [fOmegaAdd]
    | succ n ih =>
      change fOmega^[n + 1] x = _
      rw [Function.iterate_succ_apply', b, pow_succ']
      change 2 * fOmegaAdd n x = _
      rw [ih, mul_assoc]
  refine ⟨a, b, c, fun x => c x x, ?_, ?_, ?_, ?_⟩
  · intro n x y h
    rw [a, a]
    omega
  · intro x y h
    rw [b, b]
    omega
  · intro n x y h
    rw [c, c]
    exact Nat.mul_lt_mul_of_pos_left h (by positivity)
  · intro x y h
    rw [fOmegaTwo, fOmegaTwo, c, c]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (show 0 < 2 ^ x by positivity))
      (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) h.le))
