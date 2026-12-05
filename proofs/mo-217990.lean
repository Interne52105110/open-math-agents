import OMAStatements.S_mo_217990
import Mathlib

/-!
Split on the sign. For x ≥ 0, x|x| = x*x and its root is x; for x < 0, x|x| = -(x*x) < 0 and
minus the root of x*x is x. Conversely the square root squared gives back y, with signs.
-/

theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  unfold OMA.S_mo_217990.flux3 OMA.S_mo_217990.fluxThreeHalves
  constructor
  · intro x
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, if_pos (mul_nonneg hx hx), Real.sqrt_mul_self hx]
    · have h1 : ¬ (0 ≤ x * -x) := not_le.2 (by nlinarith)
      rw [abs_of_neg hx, if_neg h1, mul_neg, neg_neg, Real.sqrt_mul_self_eq_abs, abs_of_neg hx,
        neg_neg]
  · intro y
    split_ifs with hy
    · rw [abs_of_nonneg (Real.sqrt_nonneg y), Real.mul_self_sqrt hy]
    · have hy' : 0 ≤ -y := le_of_lt (neg_pos.2 (not_le.1 hy))
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul, Real.mul_self_sqrt hy', neg_neg]
