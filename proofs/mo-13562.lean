import OMAStatements.S_mo_13562
import Mathlib

/-!
Sum the exponential series and apply the scaled Gamma integral to each term.
The resulting p-series bounds the sum of integral norms, justifying the exchange.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_13562.main := by
  have geo (u : ℝ) (hu : 0 < u) :
      ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) =
        Real.exp (-u) / (1 - Real.exp (-u)) := by
    have h (n : ℕ) : Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) =
        Real.exp (-u) * Real.exp (-u) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      congr 1
      ring
    simp_rw [h]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)), div_eq_mul_inv]
  have gam (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (k - 1) =
        Real.Gamma k * c ^ (-k) := by
    simp_rw [neg_mul, mul_comm (Real.exp _)]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hk hc, one_div,
      Real.inv_rpow hc.le, Real.rpow_neg hc.le, mul_comm]
  refine ⟨?_, geo, gam, ?_, ?_⟩
  · intro m A t n
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro a k ha hk
    have hk0 : 0 < k := by linarith
    let c (n : ℕ) := a * ((n+1 : ℕ) : ℝ)
    have hc (n) : 0 < c n := by unfold c; positivity
    let F (n : ℕ) (t : ℝ) := Real.exp (-(c n) * t) * t ^ (k - 1)
    have hi (n) : (∫ t in Set.Ioi (0 : ℝ), F n t) = Real.Gamma k * c n ^ (-k) :=
      gam _ _ (hc n) hk0
    have hint (n) : IntegrableOn (F n) (Set.Ioi 0) := by
      by_contra h
      have h0 := integral_undef h
      rw [hi] at h0
      exact (mul_pos (Real.Gamma_pos_of_pos hk0) (Real.rpow_pos_of_pos (hc n) _)).ne' h0
    have hs : Summable fun n => ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
      have h := (summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow.mpr (show -k < -1 by linarith))
      apply ((h.mul_left (a ^ (-k))).mul_left (Real.Gamma k)).congr
      intro n
      rw [← Real.mul_rpow ha.le (by positivity)]
      change Real.Gamma k * c n ^ (-k) = _
      rw [← hi n]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      dsimp only
      rw [Real.norm_of_nonneg (show 0 ≤ F n t by unfold F; positivity)]
    have he : (∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k-1)) =
        ∫ t in Set.Ioi (0 : ℝ), ∑' n, F n t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [neg_mul, ← geo (a*t) (mul_pos ha ht), ← tsum_mul_right]
      apply tsum_congr
      intro n
      change Real.exp _ * t ^ (k-1) = Real.exp (-(a * ((n+1 : ℕ) : ℝ)) * t) * t ^ (k-1)
      rw [show -(a * ((n+1 : ℕ) : ℝ)) * t = -(((n+1 : ℕ) : ℝ) * (a*t)) by ring]
    rw [he, ← integral_tsum_of_summable_integral_norm (F := F) hint hs]
    simp_rw [hi]
    rw [tsum_mul_left, inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hk0).ne']
  · intro m a k ha _
    have he (j : Fin m) (n : ℕ) :
        (a j * ((n+1 : ℕ) : ℝ)) ^ (-k) = a j ^ (-k) * ((n+1 : ℕ) : ℝ) ^ (-k) :=
      Real.mul_rpow (ha j).le (by positivity)
    simp_rw [he, tsum_mul_left, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
