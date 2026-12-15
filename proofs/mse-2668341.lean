import OMAStatements.S_mse_2668341
import Mathlib

/-!
Shift the iterates by one using the neighborhood map of the step.
The reciprocal power has nonzero derivative off the pole and the coordinate
map is invertible when both factors are nonzero. At angle zero the imaginary
axis is invariant and the restriction is nonexpanding. Two paths to the
pole give different constant images.
-/

open OMA.S_mse_2668341 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mse_2668341.main := by
  have coord (a b : ℝ) : Continuous (fun w : ℂ => (⟨w.im * a, w.re * b⟩ : ℂ)) := by
    have e : (fun w : ℂ => (⟨w.im * a, w.re * b⟩ : ℂ)) =
        fun w : ℂ => ((w.im * a : ℝ) : ℂ) + ((w.re * b : ℝ) : ℂ) * Complex.I := by
      funext w
      apply Complex.ext <;> simp
    rw [e]
    fun_prop
  have ct (D : ℝ) (t : ℕ) (z : ℂ) (hz : z ≠ -1) : ContinuousAt (step D t) z := by
    have hn : z + 1 ≠ 0 := mt eq_neg_of_add_eq_zero_left hz
    exact (coord (Real.sin D) (Real.cos D)).continuousAt.comp
      (continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow t)
        (pow_ne_zero t hn))
  have pole (z : ℂ) (hz : z ≠ -1) : ∀ᶠ y in 𝓝 z, y ≠ -1 :=
    isOpen_ne.mem_nhds hz
  have shift (f : ℂ → ℂ) (z : ℂ) (hc : ContinuousAt f z)
      (he : EquicontinuousAt (fun n : ℕ => f^[n]) (f z)) :
      EquicontinuousAt (fun n : ℕ => f^[n]) z := by
    rw [Metric.equicontinuousAt_iff_right] at he ⊢
    intro ε hε
    filter_upwards [hc.eventually (he ε hε), Metric.ball_mem_nhds z hε] with y hy hb n
    cases n with
    | zero => exact (dist_comm z y).trans_lt hb
    | succ n => exact hy n
  constructor
  · intro D t ht
    let f := step D t
    have back (z : ℂ) (hz : z ≠ -1) (hf : f z ∈ fatou D t) : z ∈ fatou D t := by
      apply mem_interior_iff_mem_nhds.mpr
      have hh := (ct D t z hz).eventually (mem_interior_iff_mem_nhds.mp hf)
      filter_upwards [pole z hz, hh] with y hy h
      refine ⟨?_, shift f y (ct D t y hy) h.2⟩
      intro n
      cases n with
      | zero => exact hy
      | succ n => exact h.1 n
    refine ⟨isOpen_interior, isOpen_interior.isClosed_compl, back, ?_⟩
    intro hs hc z hz
    have localMap (x : ℂ) (hx : x ≠ -1) : map f (𝓝 x) = 𝓝 (f x) := by
      let g := fun w : ℂ => 1 / (w + 1) ^ t
      let L := fun w : ℂ => (⟨w.im * Real.sin D, w.re * Real.cos D⟩ : ℂ)
      let R := fun w : ℂ => (⟨w.im * (Real.cos D)⁻¹, w.re * (Real.sin D)⁻¹⟩ : ℂ)
      have lr : L ∘ R = id := by
        funext w
        apply Complex.ext <;> simp [L, R, hs, hc]
      have rl (w) : R (L w) = w := by
        apply Complex.ext <;> simp [L, R, hs, hc]
      have hn : x + 1 ≠ 0 := mt eq_neg_of_add_eq_zero_left hx
      have hd := (hasStrictDerivAt_const x (1 : ℂ)).fun_div
        (((hasStrictDerivAt_id x).add_const 1).fun_pow t) (pow_ne_zero t hn)
      have hg : map g (𝓝 x) = 𝓝 (g x) := hd.map_nhds_eq (by
        simp [hn, ht.ne'])
      change map (L ∘ g) (𝓝 x) = 𝓝 (L (g x))
      rw [← map_map, hg]
      refine le_antisymm (coord _ _ |>.continuousAt) ?_
      have hr : map R (𝓝 (L (g x))) ≤ 𝓝 (R (L (g x))) :=
        (coord _ _).continuousAt
      rw [rl] at hr
      have h := Filter.map_mono (m := L) hr
      rwa [map_map, lr, Filter.map_id] at h
    apply not_congr
    refine ⟨back z hz, fun h => ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    rw [← localMap z hz]
    change ∀ᶠ y in map f (𝓝 z), orbitDefined D t y ∧ EquicontinuousAt (fun n => f^[n]) y
    rw [eventually_map]
    filter_upwards [pole z hz, mem_interior_iff_mem_nhds.mp h] with y hy hh
    refine ⟨fun n => hh.1 (n+1), ?_⟩
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    rw [← localMap y hy, eventually_map]
    filter_upwards [Metric.equicontinuousAt_iff_right.mp hh.2 ε hε] with w hw n
    exact hw (n+1)
  let f := step 0 1
  have re0 (z : ℂ) : (f z).re = 0 := by simp [f, step]
  have np (z : ℂ) (h : z.re = 0) : z ≠ -1 := by
    rintro rfl
    simp at h
  have bound (z : ℂ) (h : z.re = 0) : 1 ≤ ‖z + 1‖ := by
    simpa [h] using Complex.abs_re_le_norm (z + 1)
  have contraction (z w : ℂ) (hz : z.re = 0) (hw : w.re = 0) :
      dist (f z) (f w) ≤ dist z w := by
    have h1 : z + 1 ≠ 0 := mt eq_neg_of_add_eq_zero_left (np z hz)
    have h2 : w + 1 ≠ 0 := mt eq_neg_of_add_eq_zero_left (np w hw)
    have e : f z - f w = (((z+1)⁻¹ - (w+1)⁻¹).re : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [f, step]
    rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [inv_sub_inv h1 h2, norm_div, norm_mul, add_sub_add_right_eq_sub,
      dist_comm, dist_eq_norm]
    exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (bound z hz) (bound w hw))
  have axis (z : ℂ) (hz : z.re = 0) (n : ℕ) : (f^[n] z).re = 0 := by
    cases n with
    | zero => exact hz
    | succ n => rw [Function.iterate_succ_apply']; exact re0 _
  have fat : fatou 0 1 = ({(-1 : ℂ)} : Set ℂ)ᶜ := by
    ext z
    constructor
    · intro h
      exact (interior_subset h).1 0
    intro hz
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [pole z hz] with y hy
    refine ⟨?_, shift f y (ct 0 1 y hy) ?_⟩
    · intro n
      cases n with
      | zero => exact hy
      | succ n => exact np _ (axis _ (re0 y) n)
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [(ct 0 1 (f y) (np _ (re0 y))).eventually
      (Metric.ball_mem_nhds (f (f y)) hε), Metric.ball_mem_nhds (f y) hε] with w hw hb n
    cases n with
    | zero => exact (dist_comm _ _).trans_lt hb
    | succ n =>
      induction n with
      | zero => exact (dist_comm _ _).trans_lt hw
      | succ n ih =>
        rw [Function.iterate_succ_apply' f (n+1) (f y), Function.iterate_succ_apply' f (n+1) w]
        exact lt_of_le_of_lt (contraction _ _ (axis _ (re0 y) (n+1)) (axis _ (re0 w) n)) ih
  refine ⟨fat, by simp [julia, fat], ?_⟩
  rintro ⟨g, hg, he⟩
  have path (a : ℝ) : g (-1) = ((⟨0, a⟩ : ℂ) : OnePoint ℂ) := by
    let u := fun x : ℝ => (x : ℂ) / (a * (x : ℂ) + Complex.I) - 1
    have hu : ContinuousAt u 0 := by
      unfold u
      fun_prop (disch := simp)
    have ht : Tendsto u (𝓝[≠] 0) (𝓝 (-1)) := by
      have h : Tendsto u (𝓝[≠] 0) (𝓝 (u 0)) := hu.continuousWithinAt
      simpa [u] using h
    apply tendsto_nhds_unique (hg.tendsto.comp ht)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hd : a * (x : ℂ) + Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
    have hne : u x ≠ -1 := by
      simpa [u, sub_eq_add_neg] using div_ne_zero hn hd
    rw [Function.comp_apply, he _ hne]
    congr 1
    have e : 1 / (u x + 1) = (a : ℂ) + Complex.I / x := by
      rw [show u x + 1 = _ from sub_add_cancel _ _, one_div, inv_div, add_div,
        mul_div_cancel_right₀ _ hn]
    apply Complex.ext <;> simp [step, e, Complex.div_re]
  have bad := OnePoint.coe_injective ((path 0).symm.trans (path 1))
  simpa using congrArg Complex.im bad
