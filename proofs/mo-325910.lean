import OMAStatements.S_mo_325910
import Mathlib

/-!
Compare the radial derivatives using monotonicity of cosh, then integrate
the strict inequalities. Each factor distance is bounded by the product distance.
-/

open OMA.S_mo_325910 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_325910.main := by
  have hd (k : ℝ) (hk : k ≤ 0) (t : ℝ) :
      HasDerivAt (fun x => modelDensity k x) (Real.cosh (Real.sqrt (-k) * t)) t := by
    by_cases h : k = 0
    · subst k
      simpa [modelDensity] using hasDerivAt_id' t
    · have hp := Real.sqrt_pos.2 (neg_pos.mpr (lt_of_le_of_ne hk h))
      simpa [modelDensity, h, mul_div_cancel_right₀ _ hp.ne'] using
        (((hasDerivAt_id' t).const_mul (Real.sqrt (-k))).sinh.div_const (Real.sqrt (-k)))
  have cmp (a b t : ℝ) (hab : a < b) (hb : b ≤ 0) (ht : 0 < t) :
      modelDensity b t < modelDensity a t := by
    have ha := hab.le.trans hb
    have hm : StrictMonoOn (fun x => modelDensity a x - modelDensity b x) (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _)
      · exact fun x _ => ((hd a ha x).sub (hd b hb x)).continuousAt.continuousWithinAt
      intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      change 0 < deriv (modelDensity a - modelDensity b) x
      rw [((hd a ha x).sub (hd b hb x)).deriv, sub_pos]
      exact Real.cosh_strictMonoOn (mul_nonneg (Real.sqrt_nonneg _) hx.le)
        (mul_nonneg (Real.sqrt_nonneg _) hx.le)
        (mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (neg_nonneg.mpr hb) (neg_lt_neg hab)) hx)
    have hz (k : ℝ) : modelDensity k 0 = 0 := by simp [modelDensity]
    simpa only [hz, sub_zero, sub_pos] using hm (mem_Ici.mpr le_rfl) ht.le ht
  have vol (n : ℕ) (a b r : ℝ) (hn : 2 ≤ n) (hab : a < b) (hb : b ≤ 0) (hr : 0 < r) :
      dirVol n b r < dirVol n a r := by
    have hp (x : ℝ) (hx : 0 < x) : modelDensity b x ^ (n - 1) < modelDensity a x ^ (n - 1) := by
      apply pow_lt_pow_left₀ (cmp a b x hab hb hx) _ (by omega)
      unfold modelDensity
      split
      · exact hx.le
      · exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _) hx.le))
          (Real.sqrt_nonneg _)
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hr
      (fun x _ => ((hd b hb x).continuousAt.pow _).continuousWithinAt)
      (fun x _ => ((hd a (hab.le.trans hb) x).continuousAt.pow _).continuousWithinAt)
      (fun x hx => (hp x hx.1).le) ⟨r, right_mem_Icc.mpr hr.le, hp r hr⟩
  refine ⟨cmp, vol, ?_, ?_⟩
  · intro S _ μ _ n a r K hn hr hK hi hpos
    have hc : Integrable (fun _ : S => dirVol n a r) μ := integrable_const _
    have hnon : 0 ≤ (fun u : S => dirVol n a r - dirVol n (K u) r) := by
      intro u
      apply sub_nonneg.mpr
      rcases (hK u).1.eq_or_lt with h | h
      · rw [h]
      exact (vol n a _ r hn h (hK u).2 hr).le
    have h := (integral_pos_iff_support_of_nonneg hnon (hc.sub hi)).mpr
      (hpos.trans_le (measure_mono (fun u hu => (sub_pos.mpr (vol n a _ r hn hu (hK u).2 hr)).ne')))
    rw [integral_sub hc hi, sub_pos, integral_const, smul_eq_mul] at h
    exact h
  · intro A B _ _ _ _ μ ν _ _ p q r
    suffices h : {x : A × B | Real.sqrt (dist x.1 p ^ 2 + dist x.2 q ^ 2) < r} ⊆
        Metric.ball p r ×ˢ Metric.ball q r from
      ⟨h, (measure_mono h).trans (Measure.prod_prod_le _ _)⟩
    intro x hx
    change Real.sqrt (dist x.1 p ^ 2 + dist x.2 q ^ 2) < r at hx
    constructor
    · rw [Metric.mem_ball]
      refine lt_of_le_of_lt ?_ hx
      exact (Real.le_sqrt dist_nonneg (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
    · rw [Metric.mem_ball]
      refine lt_of_le_of_lt ?_ hx
      exact (Real.le_sqrt dist_nonneg (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
