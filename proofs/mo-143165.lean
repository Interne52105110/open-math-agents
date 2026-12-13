import OMAStatements.S_mo_143165
import Mathlib

/-!
Compare coefficients. On each convolution antidiagonal the degree splits as the sum of the two indices.
-/

open PowerSeries OMA.S_mo_143165 in
theorem OMA.solution : type_of% @OMA.S_mo_143165.main := by
  constructor
  · intro R _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g
      ext n
      simp [thetaOp, mul_add]
    · intro r f
      ext n
      simp [thetaOp, mul_left_comm]
    · intro f g
      ext n
      simp only [thetaOp, coeff_mk, map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have e : (n : R) = p.1 + (p.2 : R) := by
        rw [← Nat.cast_add, show p.1 + p.2 = n by simpa using hp]
      rw [e]
      ring
    · intro n
      ext m
      by_cases h : m = n <;> simp [thetaOp, coeff_X_pow, h]
  · intro R _ _ _ f
    constructor
    · intro h
      refine ⟨coeff 0 f, ?_⟩
      ext n
      by_cases hn : n = 0
      · simp [hn]
      · have e := congrArg (coeff (R := R) n) h
        simpa [thetaOp, hn, coeff_C] using e
    · rintro ⟨c, rfl⟩
      ext n
      by_cases hn : n = 0 <;> simp [thetaOp, coeff_C, hn]
