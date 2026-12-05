import OMAStatements.S_mo_397280
import Mathlib

/-!
Since 0 ≤ sin^2 ≤ 1, x n / 4 + 1/100 ≤ x (n+1) ≤ x n / 4 + 101/100. Induction on n:
the fixed points of y ↦ y/4 + 1/100 and y ↦ y/4 + 101/100 are 1/75 and 101/75.
-/

theorem OMA.solution : type_of% @OMA.S_mo_397280.main := by
  intro θ x hx n
  induction n with
  | zero =>
    rw [pow_zero]
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have s0 := sq_nonneg (Real.sin (Real.pi * (θ n + x n / 2)))
    have s1 := Real.sin_sq_le_one (x := Real.pi * (θ n + x n / 2))
    rw [hx n, pow_succ]
    constructor <;> linarith
