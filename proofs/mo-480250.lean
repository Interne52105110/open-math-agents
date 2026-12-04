import OMAStatements.S_mo_480250
import Mathlib

/-!
Evaluate at `0`: a real polynomial `F` with `F ^ 2 = -1` would give the real number `F(0)` with
`F(0) ^ 2 = -1`, which is impossible because squares of real numbers are nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_480250.main := by
  rintro ⟨F, -, h⟩
  have h1 := congrArg (Polynomial.eval (0 : ℝ)) h
  rw [Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one] at h1
  linarith [sq_nonneg (Polynomial.eval 0 F)]
