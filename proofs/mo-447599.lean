import OMAStatements.S_mo_447599
import Mathlib

/-!
Split the nonnegative real exponent, then square the Euclidean norm.
Transfer one derivative at a time by integration by parts. The lower
derivative vanishes at both endpoints at each transfer.
-/

theorem OMA.solution : type_of% @OMA.S_mo_447599.main := by
  constructor
  · intro n m s ξ u hs r
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    constructor
    · rw [show 2 * ((m : ℝ) + s) = 2 * s + ↑(m * 2) by push_cast; ring,
        Real.rpow_add_of_nonneg hr (by positivity) (by positivity), Real.rpow_natCast,
        pow_mul, mul_pow, mul_assoc]
    · rw [pow_mul, show r ^ 2 = ∑ j : Fin n, (ξ j) ^ 2 from
        Real.sq_sqrt (by positivity)]
  · intro m a b u _ hu hz
    have hd (i : ℕ) (hi : i < 2 * m) (x : ℝ) :
        HasDerivAt (iteratedDeriv i u) (iteratedDeriv (i+1) u x) x := by
      rw [iteratedDeriv_succ]
      exact (hu.differentiable_iteratedDeriv i (by exact_mod_cast hi) x).hasDerivAt
    have hc (i : ℕ) (hi : i ≤ 2 * m) : Continuous (iteratedDeriv i u) :=
      hu.continuous_iteratedDeriv i (by exact_mod_cast hi)
    have step (k : ℕ) (hk : k ≤ m) :
        (-1 : ℝ) ^ k * (∫ x in a..b, iteratedDeriv (m-k) u x * iteratedDeriv (m+k) u x) =
          ∫ x in a..b, (iteratedDeriv m u x) ^ 2 := by
      induction k with
      | zero => simp [sq]
      | succ k ih =>
        have h₁ : m - (k+1) < 2*m := by omega
        have h₂ : m + k < 2*m := by omega
        have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (fun x _ => hd _ h₁ x) (fun x _ => hd _ h₂ x)
          ((hc _ (Nat.succ_le_of_lt h₁)).intervalIntegrable a b)
          ((hc _ (Nat.succ_le_of_lt h₂)).intervalIntegrable a b)
        rw [(hz _ h₁).1, (hz _ h₁).2, zero_mul, zero_mul, sub_zero, zero_sub,
          show m - (k+1) + 1 = m - k by omega] at h
        rw [← Nat.add_assoc, h, pow_succ, mul_assoc, neg_one_mul, neg_neg]
        exact ih (by omega)
    have factor (x : ℝ) :
        u x * ((-1 : ℝ) ^ m * iteratedDeriv (2 * m) u x) =
        (-1 : ℝ) ^ m * (u x * iteratedDeriv (2 * m) u x) := mul_left_comm _ _ _
    simp only [factor, intervalIntegral.integral_const_mul]
    simpa only [Nat.sub_self, iteratedDeriv_zero, two_mul] using step m le_rfl
