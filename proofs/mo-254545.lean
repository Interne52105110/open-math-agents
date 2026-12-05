import OMAStatements.S_mo_254545
import Mathlib

/-!
With a < 0 both τ^2 and -a ξ^2 are nonnegative and sum to 0, so both vanish; since a ≠ 0 this
forces ξ^2 = 0. The second conjunct is a ring identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  refine ⟨fun h => ?_, by ring⟩
  have h1 : τ ^ 2 = 0 := by
    nlinarith [sq_nonneg τ, mul_nonneg (neg_nonneg.mpr ha.le) (sq_nonneg ξ)]
  have h3 : a * ξ ^ 2 = 0 := by linarith
  have h2 : ξ ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_left ha.ne
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp h1, (pow_eq_zero_iff two_ne_zero).mp h2⟩
