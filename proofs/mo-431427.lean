import OMAStatements.S_mo_431427
import Mathlib

/-! From `H (n + 1) = X * H n - H n'` one gets `H (n + 1)' = (n + 1) • H n` by induction, and
differentiating the recurrence for `H (n + 2)` then gives the identity. -/

theorem OMA.solution : type_of% @OMA.S_mo_431427.main := by
  have key : ∀ n : ℕ, Polynomial.derivative (Polynomial.hermite (n + 1))
      = (n + 1) • Polynomial.hermite n := by
    intro n
    induction n with
    | zero =>
      rw [Polynomial.hermite_succ, Polynomial.hermite_zero]
      simp
    | succ k ih =>
      rw [Polynomial.hermite_succ (k + 1), Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X, ih, map_nsmul, Polynomial.hermite_succ k]
      ring
  intro n
  show Polynomial.derivative (Polynomial.hermite (n + 1 + 1)) = Polynomial.hermite (n + 1)
    + Polynomial.X * Polynomial.derivative (Polynomial.hermite (n + 1))
    - (n + 1) • Polynomial.derivative (Polynomial.hermite n)
  rw [Polynomial.hermite_succ (n + 1), Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X, key n, map_nsmul]
  ring
