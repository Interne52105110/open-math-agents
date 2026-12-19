import OMAStatements.S_mo_495119
import Mathlib

/-!
The claim is false. Take the circles `Y n` of radius `rₙ = 1 - 1/(2(n+1)) < 1` centred at the
origin. Each is embedded in the cylinder `(ℝ/2ℤ) × ℝ`, has constant curvature `1/rₙ ∈ (1, 2]`
and length `≤ 2π`. They converge as varifolds to the unit circle, which touches itself in the
cylinder at `(1,0) ~ (-1,0)`. At `p = (1,0)` the support contains the unit circle and its
translate by `(2,0)`. If the chart direction `(a,b)` has `a ≠ 0`, the graph `g` would have
derivative `a ≠ 0` at `0` along the circle, contradicting `g'(0) = 0`; if `a = 0`, the two
circles give two different heights over the same abscissa.
-/

open OMA.S_mo_495119 Filter Set Topology MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495119.main) := by
  intro hmain
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → Curve, Q = fun r t => (r * Real.cos t, r * Real.sin t) := ⟨_, rfl⟩
  have hQapp : ∀ r t, Q r t = (r * Real.cos t, r * Real.sin t) := by
    intro r t
    rw [hQ]
  have hd1 : ∀ r t : ℝ, HasDerivAt (fun s => r * Real.cos s) (r * -Real.sin t) t :=
    fun r t => (Real.hasDerivAt_cos t).const_mul r
  have hd2 : ∀ r t : ℝ, HasDerivAt (fun s => r * Real.sin s) (r * Real.cos t) t :=
    fun r t => (Real.hasDerivAt_sin t).const_mul r
  have hspeed : ∀ r, 0 < r → ∀ t, speed (Q r) t = r := by
    intro r hr t
    rw [hQ]
    show Real.sqrt (deriv (fun s => r * Real.cos s) t ^ 2 + deriv (fun s => r * Real.sin s) t ^ 2)
      = r
    rw [(hd1 r t).deriv, (hd2 r t).deriv,
      show (r * -Real.sin t) ^ 2 + (r * Real.cos t) ^ 2 = r ^ 2 by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t]
    exact Real.sqrt_sq hr.le
  have hline : ∀ r, 0 < r → ∀ t, line (Q r) t =
      (Real.sin t ^ 2 - Real.cos t ^ 2, -(2 * Real.sin t * Real.cos t)) := by
    intro r hr t
    rw [line, hspeed r hr t, hQ]
    show ((deriv (fun s => r * Real.cos s) t ^ 2 - deriv (fun s => r * Real.sin s) t ^ 2) / r ^ 2,
      2 * deriv (fun s => r * Real.cos s) t * deriv (fun s => r * Real.sin s) t / r ^ 2) = _
    rw [(hd1 r t).deriv, (hd2 r t).deriv]
    have hr2 : r ^ 2 ≠ 0 := by positivity
    congr 1 <;> rw [div_eq_iff hr2] <;> ring
  have hcurv : ∀ r, 0 < r → ∀ t, curvature (Q r) t = 1 / r := by
    intro r hr t
    rw [curvature, hspeed r hr t, hQ]
    show (deriv (fun s => r * Real.cos s) t * iteratedDeriv 2 (fun s => r * Real.sin s) t -
      deriv (fun s => r * Real.sin s) t * iteratedDeriv 2 (fun s => r * Real.cos s) t) / r ^ 3
      = 1 / r
    have hdd1 : deriv (fun s => r * Real.cos s) = fun t => r * -Real.sin t :=
      funext fun t => (hd1 r t).deriv
    have hdd2 : deriv (fun s => r * Real.sin s) = fun t => r * Real.cos t :=
      funext fun t => (hd2 r t).deriv
    have h2c : iteratedDeriv 2 (fun s => r * Real.cos s) t = r * -Real.cos t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdd1]
      exact ((Real.hasDerivAt_sin t).neg.const_mul r).deriv
    have h2s : iteratedDeriv 2 (fun s => r * Real.sin s) t = r * -Real.sin t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdd2]
      exact ((Real.hasDerivAt_cos t).const_mul r).deriv
    rw [(hd1 r t).deriv, (hd2 r t).deriv, h2c, h2s, div_eq_div_iff (pow_ne_zero 3 hr.ne') hr.ne']
    linear_combination r ^ 3 * Real.sin_sq_add_cos_sq t
  have harc : ∀ r, 0 < r → ∀ t, arcDerivCurvature (Q r) t = 0 := by
    intro r hr t
    rw [arcDerivCurvature, show curvature (Q r) = fun _ => 1 / r from funext (hcurv r hr),
      deriv_const, zero_div]
  have hemb : ∀ r, 0 < r → r < 1 → EmbeddedCurve (Q r) := by
    intro r hr hr1
    refine ⟨?_, fun t => by rw [hspeed r hr t]; exact hr, ?_, ?_⟩
    · rw [hQ]
      exact (contDiff_const.mul Real.contDiff_cos).prodMk (contDiff_const.mul Real.contDiff_sin)
    · intro t
      show project (Q r (t + 2 * Real.pi)) = project (Q r t)
      rw [hQapp, hQapp, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · intro s t h
      rw [hQapp, hQapp] at h
      simp only [project, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hIco : ∀ x, r * Real.cos x ∈ Ico (-1 : ℝ) (-1 + 2) := fun x =>
        ⟨by nlinarith [Real.neg_one_le_cos x, Real.cos_le_one x],
          by nlinarith [Real.neg_one_le_cos x, Real.cos_le_one x]⟩
      have hc := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hIco s) (hIco t)).mp h1
      exact Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' hc) (mul_left_cancel₀ hr.ne' h2)
  have hcb : ∀ r, 1 / 2 ≤ r → r < 1 → CurvatureBound (Q r) (1 / 2) (1 / 2) 3 3 := by
    intro r hr hr1
    have hr0 : 0 < r := by linarith
    refine ⟨fun t => ⟨?_, ?_, ?_, ?_⟩, fun s t => ?_⟩
    · rw [hcurv r hr0 t, lt_div_iff₀ hr0]
      linarith
    · rw [hcurv r hr0 t, div_lt_iff₀ hr0]
      linarith
    · rw [hcurv r hr0 t, abs_of_pos (by positivity : (0 : ℝ) < 1 / r), div_le_iff₀ hr0]
      linarith
    · rw [harc r hr0 t, abs_zero]
      norm_num
    · rw [harc r hr0 s, harc r hr0 t, sub_zero, abs_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Real.sInf_nonneg (by
        rintro _ ⟨k, rfl⟩
        exact abs_nonneg _)) _)
  have hlen : ∀ r, 0 < r → r < 1 → length (Q r) ≤ 8 := by
    intro r hr hr1
    rw [length]
    simp only [hspeed r hr]
    rw [intervalIntegral.integral_const, smul_eq_mul, startAngle, endAngle]
    nlinarith [mul_le_mul_of_nonneg_left hr1.le Real.pi_pos.le, Real.pi_le_four]
  have hproj : Continuous project :=
    (AddCircle.continuous_mk' (p := (2 : ℝ))).comp continuous_fst |>.prodMk continuous_snd
  have hind : ∀ φ : C(Bundle, ℝ), ∀ r, 0 < r → induced (Q r) φ =
      ∫ t in startAngle..endAngle, φ (project (r * Real.cos t, r * Real.sin t),
        (Real.sin t ^ 2 - Real.cos t ^ 2, -(2 * Real.sin t * Real.cos t))) * r := by
    intro φ r hr
    show ∫ t in startAngle..endAngle, φ (project (Q r t), line (Q r) t) * speed (Q r) t = _
    simp only [hQapp, hline r hr, hspeed r hr]
  obtain ⟨rr, hrr⟩ : ∃ rr : ℕ → ℝ, rr = fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) / 2 := ⟨_, rfl⟩
  have hrr1 : ∀ n, 1 / 2 ≤ rr n ∧ rr n < 1 := by
    intro n
    simp only [hrr]
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    constructor <;> linarith
  have hrrt : Tendsto rr atTop (𝓝 1) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2).const_sub 1
    rw [zero_div, sub_zero] at this
    rw [hrr]
    exact this
  have hweak : WeakLimit (fun n => Q (rr n)) (induced (Q 1)) := by
    intro φ _
    have hf : Continuous (Function.uncurry fun (ρ t : ℝ) =>
        φ (project (ρ * Real.cos t, ρ * Real.sin t),
          (Real.sin t ^ 2 - Real.cos t ^ 2, -(2 * Real.sin t * Real.cos t))) * ρ) := by
      show Continuous fun p : ℝ × ℝ => φ (project (p.1 * Real.cos p.2, p.1 * Real.sin p.2),
          (Real.sin p.2 ^ 2 - Real.cos p.2 ^ 2, -(2 * Real.sin p.2 * Real.cos p.2))) * p.1
      fun_prop
    have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hf startAngle endAngle
    have := (hc.tendsto 1).comp hrrt
    rw [hind φ 1 one_pos]
    refine this.congr (fun n => ?_)
    exact (hind φ (rr n) (by linarith [(hrr1 n).1])).symm
  have hGL := hmain (fun n => Q (rr n)) (induced (Q 1)) (1 / 2) (1 / 2) 3 3 8
    (by norm_num) (by norm_num) (by norm_num)
    (fun n => ⟨hemb _ (by linarith [(hrr1 n).1]) (hrr1 n).2, hcb _ (hrr1 n).1 (hrr1 n).2,
      hlen _ (by linarith [(hrr1 n).1]) (hrr1 n).2⟩) hweak
  -- positivity of an integral of a continuous nonnegative function
  have hpos_int : ∀ F : ℝ → ℝ, Continuous F → (∀ t, 0 ≤ F t) →
      ∀ θ ∈ Ioo startAngle endAngle, F θ ≠ 0 → 0 < ∫ t in startAngle..endAngle, F t := by
    intro F hF hnn θ hθ hne
    refine (intervalIntegral.integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn)
      (hF.intervalIntegrable _ _)).mpr ⟨hθ.1.trans hθ.2, ?_⟩
    exact lt_of_lt_of_le
      (((isOpen_compl_singleton.preimage hF).inter isOpen_Ioo).measure_pos volume ⟨θ, hne, hθ⟩)
      (measure_mono fun x hx => ⟨hx.1, Ioo_subset_Ioc_self hx.2⟩)
  have hnorm : ∀ t : ℝ, ‖(Real.sin t ^ 2 - Real.cos t ^ 2, -(2 * Real.sin t * Real.cos t))‖ ≤ 1 := by
    intro t
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    have hs := Real.sin_sq_add_cos_sq t
    have h1 := sq_nonneg (Real.sin t)
    have h2 := sq_nonneg (Real.cos t)
    have h3 := sq_nonneg (Real.sin t - Real.cos t)
    have h4 := sq_nonneg (Real.sin t + Real.cos t)
    apply max_le
    · apply abs_le.mpr
      constructor
      · linarith
      · linarith
    · apply abs_le.mpr
      constructor
      · nlinarith
      · nlinarith
  have htent : ∀ (p : Cylinder) (ε : ℝ) (z : Bundle),
      tent p ε z = max 0 (ε - dist z.1 p) * max 0 (2 - ‖z.2‖) := fun _ _ _ => rfl
  have hmem : ∀ θ ∈ Ioo startAngle endAngle, ∀ q : Plane,
      project q = project (Real.cos θ, Real.sin θ) → q ∈ liftedSupport (induced (Q 1)) := by
    intro θ hθ q hq
    show ∀ ε > 0, 0 < induced (Q 1) (tent (project q) ε)
    intro ε hε
    rw [hq, hind _ 1 one_pos]
    refine hpos_int _ (by fun_prop) (fun t => ?_) θ hθ ?_
    · rw [htent]
      positivity
    · rw [htent]
      simp only [one_mul, mul_one, dist_self, sub_zero]
      exact mul_ne_zero (lt_max_of_lt_right hε).ne'
        (lt_max_of_lt_right (by linarith [hnorm θ])).ne'
  have hIoo : ∀ x : ℝ, -1 < x → x < 4 → x ∈ Ioo startAngle endAngle := fun x h1 h2 =>
    ⟨by rw [startAngle]; linarith [Real.pi_gt_three], by rw [endAngle]; linarith [Real.pi_gt_three]⟩
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ liftedSupport (induced (Q 1)) :=
    hmem 0 (hIoo 0 (by norm_num) (by norm_num)) _ (by rw [Real.cos_zero, Real.sin_zero])
  obtain ⟨a, b, δ, η, g, hab, hδ, hη, _, _, hgd, hgraph, _, _⟩ := hGL _ hp
  obtain ⟨_, _, hiff⟩ := hgraph
  by_cases ha : a = 0
  · subst ha
    have hb2 : b ^ 2 = 1 := by linear_combination hab
    have e1 : ∀ᶠ θ in 𝓝 (0 : ℝ), b * Real.sin θ ∈ Ioo (-δ) δ :=
      (show Continuous fun θ => b * Real.sin θ by fun_prop).continuousAt.eventually_mem
        (Ioo_mem_nhds (by simp; linarith) (by simp; linarith))
    have e2 : ∀ᶠ θ in 𝓝 (0 : ℝ), b * (1 - Real.cos θ) ∈ Ioo (-η) η :=
      (show Continuous fun θ => b * (1 - Real.cos θ) by fun_prop).continuousAt.eventually_mem
        (Ioo_mem_nhds (by simp; linarith) (by simp; linarith))
    have e3 : ∀ᶠ θ in 𝓝 (0 : ℝ), -(b * (1 - Real.cos θ)) ∈ Ioo (-η) η :=
      (show Continuous fun θ => -(b * (1 - Real.cos θ)) by fun_prop).continuousAt.eventually_mem
        (Ioo_mem_nhds (by simp; linarith) (by simp; linarith))
    have e4 : ∀ᶠ θ in 𝓝 (0 : ℝ), θ < 1 := Iio_mem_nhds (by norm_num)
    have hev := ((e1.and (e2.and (e3.and e4))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioi 0)
    obtain ⟨θ, ⟨h1, h2, h3, h4⟩, hθ0⟩ := hev.exists
    have hθ0' : (0 : ℝ) < θ := hθ0
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0' (by linarith [Real.pi_gt_three])
    have hm1 : chart (1, 0) 0 b (b * Real.sin θ) (b * (1 - Real.cos θ)) ∈
        liftedSupport (induced (Q 1)) := by
      refine hmem θ (hIoo θ (by linarith) (by linarith)) _ (congrArg project ?_)
      simp only [chart, Prod.mk.injEq]
      exact ⟨by linear_combination (Real.cos θ - 1) * hb2, by linear_combination Real.sin θ * hb2⟩
    have hm2 : chart (1, 0) 0 b (b * Real.sin θ) (-(b * (1 - Real.cos θ))) ∈
        liftedSupport (induced (Q 1)) := by
      refine hmem (Real.pi - θ) (hIoo _ (by linarith [Real.pi_gt_three])
        (by linarith [Real.pi_le_four])) _ ?_
      rw [Real.cos_pi_sub, Real.sin_pi_sub]
      simp only [chart, project, Prod.mk.injEq]
      refine ⟨?_, by linear_combination Real.sin θ * hb2⟩
      exact (congrArg (fun x : ℝ => (x : AddCircle (2 : ℝ)))
        (show _ = -Real.cos θ + 2 by linear_combination (1 - Real.cos θ) * hb2)).trans
        (AddCircle.coe_add_period 2 (-Real.cos θ))
    have hz1 := (hiff _ h1 _ h2).mp hm1
    have hz2 := (hiff _ h1 _ h3).mp hm2
    have hprod : b * (2 * (1 - Real.cos θ)) = 0 := by linear_combination hz1 - hz2
    rcases mul_eq_zero.mp hprod with hb | hc
    · rw [hb] at hb2
      norm_num at hb2
    · have hcos : Real.cos θ = 1 := by linarith
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [hcos] at hsc
      nlinarith [mul_pos hsin hsin]
  · have ht0 : a * (Real.cos 0 - 1) + b * Real.sin 0 = 0 := by simp
    have hz0 : -b * (Real.cos 0 - 1) + a * Real.sin 0 = 0 := by simp
    have e1 : ∀ᶠ θ in 𝓝 (0 : ℝ), a * (Real.cos θ - 1) + b * Real.sin θ ∈ Ioo (-δ) δ :=
      (show Continuous fun θ => a * (Real.cos θ - 1) + b * Real.sin θ by
        fun_prop).continuousAt.eventually_mem (Ioo_mem_nhds (by rw [ht0]; linarith)
          (by rw [ht0]; linarith))
    have e2 : ∀ᶠ θ in 𝓝 (0 : ℝ), -b * (Real.cos θ - 1) + a * Real.sin θ ∈ Ioo (-η) η :=
      (show Continuous fun θ => -b * (Real.cos θ - 1) + a * Real.sin θ by
        fun_prop).continuousAt.eventually_mem (Ioo_mem_nhds (by rw [hz0]; linarith)
          (by rw [hz0]; linarith))
    have e3 : ∀ᶠ θ in 𝓝 (0 : ℝ), θ ∈ Ioo startAngle endAngle :=
      Ioo_mem_nhds (hIoo 0 (by norm_num) (by norm_num)).1 (hIoo 0 (by norm_num) (by norm_num)).2
    have heq : (fun θ => -b * (Real.cos θ - 1) + a * Real.sin θ) =ᶠ[𝓝 0]
        (g ∘ fun θ => a * (Real.cos θ - 1) + b * Real.sin θ) := by
      filter_upwards [e1, e2, e3] with θ h1 h2 h3
      have hm : chart (1, 0) a b (a * (Real.cos θ - 1) + b * Real.sin θ)
          (-b * (Real.cos θ - 1) + a * Real.sin θ) ∈ liftedSupport (induced (Q 1)) := by
        refine hmem θ h3 _ (congrArg project ?_)
        simp only [chart, Prod.mk.injEq]
        exact ⟨by linear_combination (Real.cos θ - 1) * hab,
          by linear_combination Real.sin θ * hab⟩
      exact (hiff _ h1 _ h2).mp hm
    have hz : HasDerivAt (fun θ => -b * (Real.cos θ - 1) + a * Real.sin θ)
        (-b * -Real.sin 0 + a * Real.cos 0) 0 :=
      (((Real.hasDerivAt_cos 0).sub_const 1).const_mul (-b)).add
        ((Real.hasDerivAt_sin 0).const_mul a)
    have ht : HasDerivAt (fun θ => a * (Real.cos θ - 1) + b * Real.sin θ)
        (a * -Real.sin 0 + b * Real.cos 0) 0 :=
      (((Real.hasDerivAt_cos 0).sub_const 1).const_mul a).add
        ((Real.hasDerivAt_sin 0).const_mul b)
    have hg' : HasDerivAt g 0 (a * (Real.cos 0 - 1) + b * Real.sin 0) := by
      rw [ht0]
      exact hgd
    have hz2 := (hg'.comp (0 : ℝ) ht).congr_of_eventuallyEq heq
    have := hz.unique hz2
    rw [Real.sin_zero, Real.cos_zero] at this
    exact ha (by linear_combination this)
