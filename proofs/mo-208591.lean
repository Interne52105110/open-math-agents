import OMAStatements.S_mo_208591
import Mathlib

/-!
Integrate the Laplace kernel over the parameter interval from one to one plus
lambda. Fubini turns the Gamma evaluation into the exponential difference.
The remaining estimate follows by monotonicity on the positive half-line.
-/

open MeasureTheory Set Real in
theorem OMA.solution : type_of% @OMA.S_mo_208591.main := by
  intro s hs hs'
  have ha : 0 < 1 - s := by linarith
  have hg := Real.Gamma_pos_of_pos ha
  constructor
  · intro l hl
    have hl' : 1 ≤ 1 + l := by linarith
    let F := fun x t : ℝ => t ^ (-s) * Real.exp (-t * x)
    have eval (x : ℝ) (hx : 0 < x) :
        (∫ t in Ioi (0 : ℝ), F x t) = x ^ (s - 1) * Real.Gamma (1 - s) := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hx
      rw [one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
        show -(1 - s) = s - 1 by ring, show 1 - s - 1 = -s by ring] at h
      rw [← h]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by simp only [F, neg_mul, mul_comm x t]
    have hi : Integrable (Function.uncurry F)
        ((volume.restrict (Ioc 1 (1 + l))).prod (volume.restrict (Ioi 0))) := by
      apply (integrable_prod_iff (by unfold Function.uncurry F; fun_prop)).mpr
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx' : 0 < x := lt_trans zero_lt_one hx.1
        have he : -1 < -s := by linarith
        change IntegrableOn (fun t : ℝ => t ^ (-s) * Real.exp (-t * x)) (Ioi 0)
        simpa only [Real.rpow_one, neg_mul, mul_comm x] using
          integrableOn_rpow_mul_exp_neg_mul_rpow he
            (show (0 : ℝ) < 1 by norm_num) hx'
      · have hc : ContinuousOn (fun x : ℝ => x ^ (s - 1) * Real.Gamma (1 - s))
            (Icc 1 (1 + l)) := by
          intro x hx
          have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
          exact ((continuousAt_id.rpow_const (Or.inl hx'.ne')).mul continuousAt_const).continuousWithinAt
        refine Integrable.congr (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [← eval x (lt_trans zero_lt_one hx.1)]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : 0 < t := ht
        exact (Real.norm_of_nonneg (show 0 ≤ F x t by unfold F; positivity)).symm
    have hswap := integral_integral_swap (f := F) hi
    have hleft : (∫ x in Ioc 1 (1 + l), ∫ t in Ioi (0 : ℝ), F x t) =
        ((1 + l) ^ s - 1) / s * Real.Gamma (1 - s) := by
      calc
        _ = ∫ x in Ioc 1 (1 + l), x ^ (s - 1) * Real.Gamma (1 - s) :=
          setIntegral_congr_fun measurableSet_Ioc fun x hx => eval x (lt_trans zero_lt_one hx.1)
        _ = _ := by
          rw [integral_mul_const, ← intervalIntegral.integral_of_le hl',
            integral_rpow (Or.inl (by linarith : -1 < s - 1)), sub_add_cancel, Real.one_rpow]
    have hright (t : ℝ) (ht : 0 < t) :
        (∫ x in Ioc 1 (1 + l), F x t) =
          Real.exp (-t) * (1 - Real.exp (-t * l)) * t ^ (-1 - s) := by
      unfold F
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hl',
        intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr ht.ne'),
        integral_exp, smul_eq_mul, mul_one, mul_add, mul_one, Real.exp_add,
        show (-1 : ℝ) - s = -1 + -s by ring, Real.rpow_add ht, Real.rpow_neg_one]
      ring
    rw [hleft] at hswap
    have heq := hswap.trans (setIntegral_congr_fun measurableSet_Ioi hright)
    rw [← heq]
    field_simp
  · intro M f g h hf hG
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hs.le hg.le)
    apply integral_mono_ae hG hf
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (h t ht) M) (Real.exp_pos _).le)
      (Real.rpow_nonneg ht'.le _)
