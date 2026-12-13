import OMAStatements.S_mo_503829
import Mathlib

/-!
Along a ray the distance minus time decreases and is bounded below.
Take limits in the triangle inequality. Divide the hyperbolic functions
by the growing exponential to obtain the asymptotic ratio.
-/

open OMA.S_mo_503829 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_503829.main := by
  constructor
  · intro M _ γ h
    have low (x : M) (t : ℝ) (ht : 0 ≤ t) :
        -dist (γ 0) x ≤ dist x (γ t) - t := by
      have hh := dist_triangle (γ 0) x (γ t)
      rw [h 0 t le_rfl ht, sub_zero, abs_of_nonneg ht] at hh
      linarith
    have lim (x : M) : Tendsto (fun t => dist x (γ t) - t) atTop (𝓝 (busemann γ x)) := by
      let f : Set.Ici (0 : ℝ) → ℝ := fun t => dist x (γ t) - t
      have hb : BddBelow (Set.range f) := by
        refine ⟨-dist (γ 0) x, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact low x t t.property
      apply tendsto_order.mpr
      constructor
      · intro a ha
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact ha.trans_le (ciInf_le hb (⟨t, ht⟩ : Set.Ici (0 : ℝ)))
      · intro a ha
        have hn : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.self_mem_Ici⟩⟩
        unfold busemann at ha
        obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt ha
        filter_upwards [eventually_ge_atTop (s : ℝ)] with t ht
        have hd := dist_triangle x (γ s) (γ t)
        rw [h _ _ s.property (le_trans s.property ht), abs_of_nonneg (sub_nonneg.mpr ht)] at hd
        linarith
    refine ⟨lim, ?_, ?_⟩
    · intro x y
      apply le_of_tendsto ((lim x).sub (lim y)).abs
      exact Eventually.of_forall fun t => by
        rw [sub_sub_sub_cancel_right]
        exact abs_dist_sub_le x y (γ t)
    · intro x
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (max 0 (b + dist (γ 0) x))] with t ht
      obtain ⟨a, d⟩ := max_le_iff.mp ht
      linarith [low x t a]
  · intro n K hK c
    have hc : 0 < c := Real.sqrt_pos.mpr (neg_pos.mpr hK)
    have inf : Tendsto (fun r : ℝ => c*r) atTop atTop :=
      tendsto_id.const_mul_atTop hc
    have z := Real.tendsto_exp_neg_atTop_nhds_zero.comp inf
    have q : Tendsto (fun r : ℝ => Real.exp (-(c*r)) / Real.exp (c*r)) atTop (𝓝 0) :=
      z.div_atTop (Real.tendsto_exp_atTop.comp inf)
    have rat : Tendsto (fun r : ℝ => Real.cosh (c*r) / Real.sinh (c*r)) atTop (𝓝 1) := by
      have u := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℝ))
      have v := (u.add q).div (u.sub q) (by norm_num)
      rw [add_zero, sub_zero, div_one] at v
      refine v.congr fun r => ?_
      rw [Real.cosh_eq, Real.sinh_eq, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← div_div_div_cancel_right₀ (Real.exp_pos (c*r)).ne' (Real.exp (c*r) + _)
          (Real.exp (c*r) - _), add_div, sub_div, div_self (Real.exp_pos _).ne']
      rfl
    let A := ((n-1 : ℕ) : ℝ) * c
    have t := rat.const_mul A
    rw [mul_one] at t
    refine ⟨t, tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    intro I r L C hl hr he
    exact le_of_tendsto_of_tendsto hl ((t.comp hr).mul_const C) he
