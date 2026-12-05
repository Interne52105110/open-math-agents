import OMAStatements.S_mo_259569
import Mathlib

/-!
Telescoping: with a k = 2^k sin(π/2^k) and x = π/2^(n+1), the double angle formula gives
a (n+1) - a n = 2^(n+1) sin x (1 - cos x). The terms are nonnegative, a 0 = sin π = 0, and
a N = π sinc(π/2^N) tends to π sinc 0 = π.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_259569.main := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun k => (2 : ℝ) ^ k * Real.sin (Real.pi / 2 ^ k) :=
    ⟨_, rfl⟩
  have hterm : ∀ n : ℕ, (2 : ℝ) ^ (n + 1) * Real.sin (Real.pi / 2 ^ (n + 1)) *
      (1 - Real.cos (Real.pi / 2 ^ (n + 1))) = a (n + 1) - a n := by
    intro n
    have h2 : Real.pi / 2 ^ n = 2 * (Real.pi / 2 ^ (n + 1)) := by
      rw [eq_comm, pow_succ, mul_div_assoc', mul_comm (2 : ℝ) Real.pi,
        mul_div_mul_right _ _ two_ne_zero]
    rw [ha]
    simp only
    rw [h2, Real.sin_two_mul, pow_succ]
    ring
  have hnn : ∀ n : ℕ, 0 ≤ (2 : ℝ) ^ (n + 1) * Real.sin (Real.pi / 2 ^ (n + 1)) *
      (1 - Real.cos (Real.pi / 2 ^ (n + 1))) := by
    intro n
    refine mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (pow_nonneg (by norm_num) _))
        (div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))))) (sub_nonneg.2 (Real.cos_le_one _))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  simp_rw [hterm, Finset.sum_range_sub]
  have ha0 : a 0 = 0 := by
    rw [ha]
    simp
  have hform : ∀ n : ℕ, Real.pi * Real.sinc (Real.pi / 2 ^ n) = a n - a 0 := by
    intro n
    have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    have hx : Real.pi / 2 ^ n ≠ 0 := div_ne_zero Real.pi_pos.ne' h2n
    rw [ha0, sub_zero, ha, Real.sinc_of_ne_zero hx, eq_comm, mul_div_assoc', eq_div_iff hx]
    linear_combination (Real.pi * Real.sin (Real.pi / 2 ^ n)) * mul_inv_cancel₀ h2n
  have hx : Tendsto (fun n : ℕ => Real.pi / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hlim := ((Real.continuous_sinc.tendsto 0).comp hx).const_mul Real.pi
  rw [Real.sinc_zero, mul_one] at hlim
  exact hlim.congr hform
