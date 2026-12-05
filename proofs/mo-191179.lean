import OMAStatements.S_mo_191179
import Mathlib

/-!
The polynomial u = C x^2 - A y^2 is continuous, its partial derivatives are computed
with the standard rules, and the last two facts are ring identities.
-/

theorem OMA.solution : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  refine ⟨?_, ?_, ?_, by ring, ?_⟩
  · unfold OMA.S_mo_191179.u
    fun_prop
  · intro x y
    constructor
    · show HasDerivAt (fun t => C * t ^ 2 - A * y ^ 2) (2 * C * x) x
      have h := ((hasDerivAt_pow 2 x).const_mul C).sub_const (A * y ^ 2)
      rw [show (2:ℕ) - 1 = 1 from rfl, pow_one] at h
      push_cast at h
      exact h.congr_deriv (by ring)
    · show HasDerivAt (fun t => C * x ^ 2 - A * t ^ 2) (-2 * A * y) y
      have h := ((hasDerivAt_pow 2 y).const_mul A).const_sub (C * x ^ 2)
      rw [show (2:ℕ) - 1 = 1 from rfl, pow_one] at h
      push_cast at h
      exact h.congr_deriv (by ring)
  · intro x y
    refine ⟨?_, hasDerivAt_const _ _, ?_⟩
    · simpa using (hasDerivAt_id x).const_mul (2 * C)
    · simpa using (hasDerivAt_id y).const_mul (-2 * A)
  · unfold OMA.S_mo_191179.u
    intro h
    apply hA
    linarith
