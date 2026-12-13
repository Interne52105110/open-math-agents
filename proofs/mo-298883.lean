import OMAStatements.S_mo_298883
import Mathlib

/-!
Commute the last factor past the derivative and apply induction.
The polynomial representation uses the product rule for X.
-/

open OMA.S_mo_298883 in
theorem OMA.solution : type_of% @OMA.S_mo_298883.main := by
  constructor
  · intro A _ x d h
    refine ⟨?_, ?_, ?_⟩
    · intro n
      induction n with
      | zero => simpa using h
      | succ n ih =>
        calc
          _ = (d * x ^ (n + 1) - x ^ (n + 1) * d) * x +
              x ^ (n + 1) * (d * x - x * d) := by
                rw [pow_succ x (n + 1)]
                noncomm_ring
          _ = _ := by
            rw [ih, h, mul_one, mul_assoc, ← pow_succ, Nat.cast_succ (n + 1), add_mul, one_mul]
    · simpa [fourierSwap, sub_eq_add_neg, add_comm] using h
    · change (- -x, - -d) = (x, d)
      simp
  · intro R _
    apply LinearMap.ext
    intro p
    change Polynomial.derivative (Polynomial.X * p) - Polynomial.X * Polynomial.derivative p = p
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, add_sub_cancel_right]
