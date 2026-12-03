import OMAStatements.S_oeis_a160474
import Mathlib

/-!
The sum S r inside zetaPolynomial satisfies S (r+1) = S r * f (r+1) + C (c (r+1)), so its
coefficients satisfy a two-term recurrence with factor stepScale (r+1). The row denominators are
nonzero, and the ratio zl (t+3) * p (t+1) equals p (t+2) * stepScale (t+2) after simplifying the
factorials; combining these gives the recurrence.
-/

open OMA.S_oeis_a160474 Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a160474.main := by
  have hl : ∀ x y : ℚ, x ≠ 0 → y ≠ 0 → rationalLcm x y ≠ 0 := by
    intro x y hx hy
    unfold rationalLcm
    apply div_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero
        (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)) y.den_ne_zero)
        (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hy)) x.den_ne_zero))
    · exact mul_ne_zero (Nat.cast_ne_zero.mpr x.den_ne_zero) (Nat.cast_ne_zero.mpr y.den_ne_zero)
  have hp : ∀ r, rowDenominator r ≠ 0 ∧ rowDenominator (r + 1) ≠ 0 := by
    intro r
    induction r with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [rowDenominator]
        exact one_ne_zero
      · show rowDenominator 1 ≠ 0
        rw [rowDenominator]
        exact Nat.cast_ne_zero.mpr (Rat.den_ne_zero _)
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      rw [rowDenominator]
      exact hl _ _ (mul_ne_zero ih.2 (by positivity)) (Nat.cast_ne_zero.mpr (Rat.den_ne_zero _))
  have hS : ∀ r : ℕ, (∑ j ∈ Finset.Icc 1 (r + 1), C (constantInput j) * ∏ k ∈ Finset.Ioc j (r + 1),
      (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))) =
      (∑ j ∈ Finset.Icc 1 r, C (constantInput j) * ∏ k ∈ Finset.Ioc j r,
      (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))) *
      (C (stepScale (r + 1)) * (X - C (((r + 1 : ℕ) : ℚ) ^ 2))) + C (constantInput (r + 1)) := by
    intro r
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), Finset.Ioc_self, Finset.prod_empty,
      mul_one, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.prod_Ioc_succ_top (Finset.mem_Icc.mp hj).2, mul_assoc]
  have hcoef : ∀ r i : ℕ, (∑ j ∈ Finset.Icc 1 (r + 1), C (constantInput j) *
      ∏ k ∈ Finset.Ioc j (r + 1), (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))).coeff (i + 1) =
      stepScale (r + 1) * ((∑ j ∈ Finset.Icc 1 r, C (constantInput j) * ∏ k ∈ Finset.Ioc j r,
      (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))).coeff i - ((r + 1 : ℕ) : ℚ) ^ 2 *
      (∑ j ∈ Finset.Icc 1 r, C (constantInput j) * ∏ k ∈ Finset.Ioc j r,
      (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))).coeff (i + 1)) := by
    intro r i
    rw [hS r, coeff_add, coeff_C_succ, add_zero, mul_left_comm _ (C (stepScale (r + 1))),
      coeff_C_mul, coeff_mul_X_sub_C]
    ring
  intro n m hn hm
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, m = u + 2 := ⟨m - 2, by omega⟩
  have h4 : zl (t + 3) * rowDenominator (t + 1) = rowDenominator (t + 2) * stepScale (t + 2) := by
    have hp1 := (hp t).2
    rw [zl, a160476, a160476, show t + 3 - 1 = t + 2 by omega, show t + 2 - 1 = t + 1 by omega,
      show 2 * (t + 3) - 3 = 2 * t + 1 + 2 by omega, show 2 * (t + 2) - 3 = 2 * t + 1 by omega,
      show 2 * (t + 3) - 1 = 2 * t + 3 + 1 + 1 by omega, show 2 * (t + 2) - 1 = 2 * t + 3 by omega,
      Nat.factorial_succ (2 * t + 3 + 1), Nat.factorial_succ (2 * t + 3), stepScale]
    push_cast
    field_simp
    ring
  have key := hcoef (t + 1) u
  rw [show t + 1 + 1 = t + 2 by omega] at key
  rw [zeta, zeta, zeta, show t + 3 - 1 = t + 2 by omega, show t + 2 - 1 = t + 1 by omega,
    show u + 2 - 1 = u + 1 by omega, show u + 1 - 1 = u by omega, zetaPolynomial, zetaPolynomial]
  simp only [coeff_C_mul]
  rw [key, ← mul_assoc, ← h4]
  ring
