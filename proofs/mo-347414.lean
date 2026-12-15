import OMAStatements.S_mo_347414
import Mathlib

/-!
Bound the perturbations uniformly using continuity at zero. At opposite
sine extrema the second derivatives have magnitude growing cubically,
while the exponential factor stays above one half.
-/

open OMA.S_mo_347414 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_347414.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X d s D ε hD hd hb hs ht δ hδ
    have h := ht.abs.mul_const D
    rw [abs_zero, zero_mul] at h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hδ))
    refine ⟨N, fun n hn x y => ?_⟩
    have b := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb x y) (abs_nonneg (ε n))) (hN n hn)
    obtain ⟨l,u⟩ := hs n x y
    apply abs_lt.mpr
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (ε n)) (hd x y)]
    · nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (ε n)) (hd x y)]
  · intro δ hδ
    obtain ⟨η,hη,h⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_exp.continuousAt (x := 0)) δ hδ
    obtain ⟨N,hN⟩ := exists_nat_gt (2 / η)
    refine ⟨N, fun n hn x => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have b : 2 / ((n : ℝ) + 1) < η :=
      (div_lt_iff₀' (by positivity : 0 < (n : ℝ) + 1)).mpr (by
        have := (div_lt_iff₀ hη).mp hN
        nlinarith)
    rw [← Real.exp_zero, ← Real.dist_eq]
    apply h
    rw [Real.dist_eq, sub_zero, conformalLogFactor, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) + 1))]
    calc
      _ ≤ 2 * (1 / ((n : ℝ) + 1) * 1) := by gcongr; exact Real.abs_sin_le_one _
      _ < η := by rw [mul_one, ← mul_div_assoc, mul_one]; exact b
  · intro M
    obtain ⟨N,hN⟩ := exists_nat_gt (2 * M + 4)
    refine ⟨N + 4, fun n hn => ?_⟩
    let a : ℝ := n + (1 : ℝ)
    have h4 : 4 ≤ a := by dsimp [a]; exact_mod_cast (show 4 ≤ n + 1 by omega)
    have ha : 0 < a := by linarith
    have hM : 2 * M < a ^ 3 := by
      have h : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
      have h' : 2 * M < a := by dsimp [a]; linarith
      exact h'.trans_le (le_self_pow₀ (by linarith) (by decide))
    have hd : deriv (conformalLogFactor n) = fun x => 1 / a * (Real.cos (a^2 * x) * a^2) := by
      funext x
      change deriv (fun y : ℝ => 1 / a * Real.sin (a^2 * y)) x = _
      simpa only [mul_one] using
        ((((hasDerivAt_id' x).const_mul (a^2)).sin).const_mul (1 / a)).deriv
    have formula (t : ℝ) : conformalGaussCurvature n (t / a^2) =
        Real.exp (-2 * (1 / a * Real.sin t)) * a^3 * Real.sin t := by
      have dd := (((((hasDerivAt_id' (t / a^2)).const_mul (a^2)).cos).mul_const
        (a^2)).const_mul (1 / a)).deriv
      rw [conformalGaussCurvature, hd, dd]
      change -Real.exp (-2 * (1 / a * Real.sin (a^2 * (t / a^2)))) * _ = _
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne')]
      field_simp
    have lo (t : ℝ) : M < Real.exp (-2 * (1 / a * Real.sin t)) * a^3 := by
      have h : 1 / a * Real.sin t ≤ 1 / 4 := by
        calc
          _ ≤ 1 / a * 1 := by gcongr; exact Real.sin_le_one _
          _ ≤ 1 / 4 := by rw [mul_one]; gcongr
      have he : 1 / 2 ≤ Real.exp (-2 * (1 / a * Real.sin t)) :=
        le_trans (by linarith) (Real.add_one_le_exp _)
      nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ a^3 by positivity)]
    constructor
    · refine ⟨(Real.pi / 2) / a^2, ?_⟩
      rw [formula, Real.sin_pi_div_two, mul_one]
      simpa only [Real.sin_pi_div_two, mul_one] using lo (Real.pi / 2)
    · refine ⟨-(Real.pi / 2) / a^2, ?_⟩
      rw [formula, Real.sin_neg, Real.sin_pi_div_two, mul_neg_one, neg_lt_neg_iff]
      simpa only [Real.sin_neg, Real.sin_pi_div_two] using lo (-(Real.pi / 2))
