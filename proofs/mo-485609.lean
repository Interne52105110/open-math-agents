import OMAStatements.S_mo_485609
import Mathlib

/-!
Bound each multiplier before summing squares. The exponential tangent inequality
at zero gives the sharp maximum after rescaling by the exponent.
-/

open OMA.S_mo_485609 in
theorem OMA.solution : type_of% @OMA.S_mo_485609.main := by
  intro N l u t a b hl ht _ _
  have tp : 0 < t := by linarith
  have lp (i : Fin N) : 0 < l i := lt_of_lt_of_le zero_lt_one (hl i)
  have bound (p x : ℝ) (hp : 0 ≤ p) (hx : 0 < x) :
      x ^ p * Real.exp (-x) ≤ smoothConst p := by
    unfold smoothConst
    split
    · have : p = 0 := by linarith
      simp [this, Real.exp_le_one_iff, hx.le]
    · have pp : 0 < p := by linarith
      have h : x ≤ p / Real.exp 1 * Real.exp (x / p) := by
        have h₁ := Real.add_one_le_exp (x / p - 1)
        rw [Real.exp_sub] at h₁
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact (div_le_iff₀' pp).mp (by linarith)
      have h₂ := Real.rpow_le_rpow hx.le h hp
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
        div_mul_cancel₀ _ pp.ne'] at h₂
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr h₂
  have lift (v : Fin N → ℝ) (c : ℝ) (hc : 0 ≤ c)
      (h : ∀ i, l i ^ (b - a) * |v i| ≤ c) :
      scaleNorm l b (fun i => v i * u i) ≤ c * scaleNorm l a u := by
    unfold scaleNorm
    rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    have hi := lp i
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (show 0 ≤ l i ^ (b - a) * |v i| by positivity) (h i) 2)
      (show 0 ≤ l i ^ (2 * a) * u i ^ 2 by positivity)
    rw [mul_pow, sq_abs, ← Real.rpow_mul_natCast hi.le, Nat.cast_ofNat] at hh
    calc
      _ = l i ^ ((b - a) * 2) * v i ^ 2 * (l i ^ (2 * a) * u i ^ 2) := by
        rw [show 2 * b = (b - a) * 2 + 2 * a by ring, Real.rpow_add hi]
        ring
      _ ≤ _ := hh
  have sc (p : ℝ) : 0 ≤ smoothConst p := by
    unfold smoothConst
    split
    · exact zero_le_one
    · have : 0 < p := by linarith
      positivity
  have scale (p : ℝ) (i : Fin N) :
      l i ^ p = (l i / t) ^ p * t ^ p := by
    rw [← Real.mul_rpow (div_pos (lp i) tp).le tp.le, div_mul_cancel₀ _ tp.ne']
  refine ⟨?_, ?_, ?_⟩
  · apply lift _ _ (mul_nonneg (sc _) (by positivity))
    intro i
    rw [abs_of_pos (Real.exp_pos _)]
    by_cases h : b - a ≤ 0
    · rw [smoothConst, if_pos h, max_eq_right h, Real.rpow_zero, one_mul]
      exact mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos (hl i) h)
        (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos (lp i) tp).le))
    · rw [max_eq_left (le_of_not_ge h), scale, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (bound _ _ (le_of_not_ge h) (div_pos (lp i) tp))
        (by positivity)
  · intro h h'
    rw [show (fun i => Real.exp (-(l i / t)) * u i - u i) =
      fun i => (Real.exp (-(l i / t)) - 1) * u i by funext i; ring]
    apply lift (fun i => Real.exp (-(l i / t)) - 1) _ (by positivity)
    intro i
    have hx := div_pos (lp i) tp
    rw [scale, mul_right_comm]
    conv_rhs => rw [← one_mul (t ^ (b - a))]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))),
      show b - a = -(a - b) by ring, Real.rpow_neg hx.le, inv_mul_le_iff₀ (by positivity),
      mul_one]
    rcases le_total (l i / t) 1 with hi | hi
    · exact le_trans (by linarith [Real.add_one_le_exp (-(l i / t))] :
        -(Real.exp (-(l i / t)) - 1) ≤ l i / t)
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hi h')
    · exact le_trans (by linarith [Real.exp_pos (-(l i / t))] :
        -(Real.exp (-(l i / t)) - 1) ≤ 1) (Real.one_le_rpow hi (sub_nonneg.mpr h))
  · intro h
    apply lift _ _ (mul_nonneg (sc _) (by positivity))
    intro i
    have hi := lp i
    rw [abs_of_pos (by positivity)]
    calc
      _ = ((l i / t) ^ (b - a + 1) * Real.exp (-(l i / t))) * t ^ (b - a - 1) := by
        rw [Real.rpow_add_one (div_pos hi tp).ne', Real.rpow_sub_one tp.ne', scale]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (bound _ _ h (div_pos hi tp)) (by positivity)
