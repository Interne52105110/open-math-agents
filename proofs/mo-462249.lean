import OMAStatements.S_mo_462249
import Mathlib

/-!
Apply the chain rule, then maximize each signed solution after multiplying
by the exponential weight and subtracting a small positive multiple of time.
The mean value theorem controls the second derivative at a spatial maximum.
A left derivative suffices even at the last time.
-/

open Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_462249.main := by
  constructor
  · intro F u ux uxx uxxx vt x Fu Fq Fp hF hu hx hxx ht
    have he := ht.unique (hF.comp_hasDerivAt x (hu.prodMk (hx.prodMk hxx)))
    rw [he]
    simp
    ring
  intro P T M K v vt vx vxx a b c hP hT hK hc hp ht hx hxx ha hM he h0
  have curvature (f g : ℝ → ℝ) (x d : ℝ) (hm : ∀ y, f y ≤ f x)
      (hf : ∀ y, HasDerivAt f (g y) y) (hg : HasDerivAt g d x) :
      g x = 0 ∧ d ≤ 0 := by
    have hz : g x = 0 := (show IsLocalMax f x from
      Filter.Eventually.of_forall hm).hasDerivAt_eq_zero (hf x)
    refine ⟨hz, ?_⟩
    by_contra! hd
    have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
    obtain ⟨y,hy,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl.eventually (Ioi_mem_nhds hd))
    obtain ⟨z,hz',heq⟩ := exists_hasDerivAt_eq_slope f g (show x < y from hy)
      (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
    have hpos : 0 < slope g x z := hs hz'
    rw [slope_def_field, hz, sub_zero, heq] at hpos
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm y)) (sub_nonneg.mpr (le_of_lt (show x < y from hy))))
      (sub_nonneg.mpr hz'.1.le))) hpos
  have bound (r : ℝ) (hr : ∀ y, r * v y 0 ≤ K) (x : ℝ) (t : ℝ) (ht' : t ∈ Icc 0 T) :
      r * v x t ≤ K * Real.exp (M*t) := by
    by_contra! hbad
    have hbad' : K < r * v x t * Real.exp (-(M*t)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
      exact hbad
    obtain ⟨ε,hε,hsmall⟩ := exists_between (div_pos (sub_pos.mpr hbad')
      (show 0 < T + 1 by linarith))
    rw [lt_div_iff₀ (by linarith : 0 < T + 1)] at hsmall
    let W (p : ℝ × ℝ) := r * v p.1 p.2 * Real.exp (-(M*p.2)) - ε*p.2
    have hw : ContinuousOn W (Icc 0 P ×ˢ Icc 0 T) := by
      have hv : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc 0 P ×ˢ Icc 0 T) :=
        hc.mono (Set.prod_mono (subset_univ _) Subset.rfl)
      exact ((continuousOn_const.mul hv).mul
        (continuousOn_const.mul continuous_snd.continuousOn).neg.rexp).sub
          (continuousOn_const.mul continuous_snd.continuousOn)
    obtain ⟨⟨y,s⟩,⟨_,hs⟩,hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ⟨(0,0),⟨le_rfl,hP.le⟩,le_rfl,hT⟩ hw
    change s ∈ Icc 0 T at hs
    have hglobal (z u : ℝ) (hu : u ∈ Icc 0 T) : W (z,u) ≤ W (y,s) := by
      let k := ⌊z/P⌋
      have hl : (k : ℝ)*P ≤ z := (le_div_iff₀ hP).mp (Int.floor_le _)
      have hh : z < ((k : ℝ)+1)*P := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one _)
      have hz : z - k • P ∈ Icc 0 P := by
        rw [zsmul_eq_mul]
        constructor <;> linarith
      have hper : Function.Periodic (fun w => v w u) P := fun w => hp w u
      have eq : v (z - k • P) u = v z u := (hper.zsmul k).sub_eq z
      have hh' := hmax (show (z - k • P,u) ∈ Icc 0 P ×ˢ Icc 0 T from ⟨hz,hu⟩)
      change W (z - k • P,u) ≤ W (y,s) at hh'
      simpa only [W, eq] using hh'
    have hlarge : K < W (y,s) := by
      apply lt_of_lt_of_le _ (hglobal x t ht')
      change K < r * v x t * Real.exp (-(M*t)) - ε*t
      linarith [mul_le_mul_of_nonneg_left ht'.2 hε.le]
    have hs0 : 0 < s := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h] at hlarge
        simp [W] at hlarge
        exact False.elim ((hr y).not_gt hlarge)
      · exact h
    have hpos : 0 < r * v y s := by
      apply pos_of_mul_pos_left _ (Real.exp_pos (-(M*s))).le
      change K < r * v y s * Real.exp (-(M*s)) - ε*s at hlarge
      linarith [mul_pos hε hs0]
    have hsp (z : ℝ) : r * v z s ≤ r * v y s := by
      apply le_of_mul_le_mul_right _ (Real.exp_pos (-(M*s)))
      exact (sub_le_sub_iff_right (ε*s)).mp (hglobal z s hs)
    obtain ⟨hz,hneg⟩ := curvature (fun z => r * v z s) (fun z => r * vx z s) y
      (r * vxx y s) hsp (fun z => (hx z s hs).const_mul r) ((hxx y s hs).const_mul r)
    have hdt : r * vt y s ≤ M * (r * v y s) := by
      rw [he y s hs]
      calc
        _ = a y s * (r * vxx y s) + b y s * (r * vx y s) + c y s * (r * v y s) := by ring
        _ ≤ _ := by
          rw [hz, mul_zero, add_zero]
          linarith [mul_nonpos_of_nonneg_of_nonpos (ha y s hs) hneg,
            mul_le_mul_of_nonneg_right (hM y s hs) hpos.le]
    have hd : HasDerivAt (fun u => W (y,u))
        (r * vt y s * Real.exp (-(M*s)) + r * v y s * (Real.exp (-(M*s)) * (-(M*1))) - ε*1) s :=
      (((ht y s hs).const_mul r).mul ((hasDerivAt_id' s).const_mul M).neg.exp).sub
        ((hasDerivAt_id' s).const_mul ε)
    have hnon := ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
      (show ∀ᶠ u in 𝓝[<] s, 0 ≤ slope (fun u => W (y,u)) s u from by
        filter_upwards [Ioo_mem_nhdsLT hs0] with u hu
        rw [slope_def_field]
        exact div_nonneg_of_nonpos (sub_nonpos.mpr (hglobal y u ⟨hu.1.le,hu.2.le.trans hs.2⟩))
          (sub_nonpos.mpr hu.2.le))
    linarith [mul_le_mul_of_nonneg_right hdt (Real.exp_pos (-(M*s))).le]
  intro x t ht'
  apply abs_le.mpr
  constructor
  · have hh := bound (-1) (fun y => by simpa using (neg_le_abs (v y 0)).trans (h0 y)) x t ht'
    linarith
  · simpa using bound 1 (fun y => by simpa using (le_abs_self (v y 0)).trans (h0 y)) x t ht'
