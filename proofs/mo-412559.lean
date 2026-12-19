import OMAStatements.S_mo_412559
import Mathlib

/-!
Disproof. Take R = 4, inner collar the identity and outer collar the Mobius map
M z = 4 (2z - 1) / (2 - z), which sends the unit circle onto the circle of radius 4.
If F is a conformal equivalence onto a concentric marked annulus, then F z = c z near the
inner boundary, hence on the whole (connected) open annulus by the identity theorem.
At the outer end this forces c M z = b z for z = r and z = -r with r = 1 - d/2,
which gives r ^ 2 = 1, a contradiction.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412559.main) := by
  intro hmain
  let M : ℂ → ℂ := fun z => 4 * (2 * z - 1) / (2 - z)
  have hden : ∀ z : ℂ, ‖z‖ ≤ 1 → (2 - z) ≠ 0 := by
    intro z hz h
    have h2 : z = 2 := by linear_combination -h
    rw [h2, Complex.norm_two] at hz
    norm_num at hz
  have hid : ∀ z : ℂ, ‖2 - z‖ ^ 2 - ‖2 * z - 1‖ ^ 2 = 3 * (1 - ‖z‖ ^ 2) := by
    intro z
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
      Complex.one_im]
    ring
  have hbig : ∀ u : ℂ, 9 / 10 ≤ ‖u‖ → ‖u‖ ≤ 1 →
      2 < ‖M u‖ ∧ ‖M u‖ ≤ 4 ∧ (‖u‖ < 1 → ‖M u‖ < 4) ∧ (‖u‖ = 1 → ‖M u‖ = 4) := by
    intro u h1 h2
    have hd := hden u h2
    have hm : M u * (2 - u) = 4 * (2 * u - 1) := div_mul_cancel₀ _ hd
    have hk := congrArg norm hm
    rw [norm_mul, norm_mul, Complex.norm_ofNat] at hk
    have hP1 : 1 ≤ ‖2 - u‖ := by
      have := norm_sub_norm_le (2 : ℂ) u
      rw [Complex.norm_two] at this
      linarith
    have hsq : ‖M u‖ ^ 2 * ‖2 - u‖ ^ 2 = 16 * (‖2 - u‖ ^ 2 - 3 * (1 - ‖u‖ ^ 2)) := by
      rw [← mul_pow, hk]
      linear_combination (-16) * hid u
    have hN0 := norm_nonneg (M u)
    have hP2 : 1 ≤ ‖2 - u‖ ^ 2 := by nlinarith
    have ht0 : 0 ≤ ‖u‖ := norm_nonneg u
    have ht2 : 81 / 100 ≤ ‖u‖ ^ 2 := by nlinarith
    have ht3 : ‖u‖ ^ 2 ≤ 1 := by nlinarith
    have hA : 2 < ‖M u‖ := by
      by_contra hc
      rw [not_lt] at hc
      have h4 : ‖M u‖ ^ 2 ≤ 4 := by nlinarith
      have := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖2 - u‖)
      nlinarith
    have hB : ‖M u‖ ≤ 4 := by
      by_contra hc
      rw [not_le] at hc
      have h16 : 16 < ‖M u‖ ^ 2 := by nlinarith
      have := mul_lt_mul_of_pos_right h16 (by linarith : (0:ℝ) < ‖2 - u‖ ^ 2)
      nlinarith
    refine ⟨hA, hB, fun hlt => ?_, fun heq => ?_⟩
    · by_contra hc
      rw [not_lt] at hc
      have h16 : 16 ≤ ‖M u‖ ^ 2 := by nlinarith
      have h17 := mul_le_mul_of_nonneg_right h16 (sq_nonneg ‖2 - u‖)
      have h18 : ‖u‖ ^ 2 < 1 := by nlinarith
      nlinarith
    · have h16 : ‖M u‖ ^ 2 * ‖2 - u‖ ^ 2 = 16 * ‖2 - u‖ ^ 2 := by rw [hsq, heq]; ring
      have h16' : ‖M u‖ ^ 2 = 16 := mul_right_cancel₀ (ne_of_gt (by linarith)) h16
      nlinarith
  have hpc : IsPreconnected (OMA.S_mo_412559.openAnnulus 4) := by
    have himg : (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
        (Set.Ioo (1:ℝ) 4 ×ˢ Set.univ) = OMA.S_mo_412559.openAnnulus 4 := by
      ext z
      constructor
      · rintro ⟨⟨r, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
        have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_of_nonneg (by linarith)]
        show 1 < ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ ∧
          ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ < 4
        rw [hn]
        exact ⟨h1, h2⟩
      · intro hz
        have hz' : 1 < ‖z‖ ∧ ‖z‖ < 4 := hz
        exact ⟨(‖z‖, Complex.arg z), Set.mk_mem_prod (Set.mem_Ioo.mpr ⟨hz'.1, hz'.2⟩)
          (Set.mem_univ _), Complex.norm_mul_exp_arg_mul_I z⟩
    rw [← himg]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
      (Continuous.continuousOn (by fun_prop))
  have hinner : OMA.S_mo_412559.IsCollar 4 1 (OMA.S_mo_412559.innerBand (1 / 2)) id := by
    refine ⟨Set.bijOn_id _, ?_, analyticOnNhd_id, id, analyticOnNhd_id, fun z _ => rfl⟩
    intro z hz
    have hz' : (1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + 1 / 2) ∧ ¬ ‖z‖ = 1 := hz
    show 1 < ‖z‖ ∧ ‖z‖ < 4
    exact ⟨lt_of_le_of_ne hz'.1.1 (Ne.symm hz'.2), by linarith [hz'.1.2]⟩
  have houter : OMA.S_mo_412559.IsCollar 4 4 (OMA.S_mo_412559.outerBand (1 / 10)) M := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro z hz
      have hz' : ‖z‖ = 1 := hz
      show ‖M z‖ = 4
      exact (hbig z (by rw [hz']; norm_num) hz'.le).2.2.2 hz'
    · intro z1 hz1 z2 hz2 heq
      have h1 : ‖z1‖ = 1 := hz1
      have h2 : ‖z2‖ = 1 := hz2
      have heq' : 4 * (2 * z1 - 1) / (2 - z1) = 4 * (2 * z2 - 1) / (2 - z2) := heq
      rw [div_eq_div_iff (hden z1 h1.le) (hden z2 h2.le)] at heq'
      linear_combination (1 / 12) * heq'
    · intro w hw
      have hw' : ‖w‖ = 4 := hw
      have hw8 : w + 8 ≠ 0 := by
        intro h
        have h8 : w = -8 := by linear_combination h
        rw [h8, norm_neg, Complex.norm_ofNat] at hw'
        norm_num at hw'
      have hidw : ‖2 * w + 4‖ ^ 2 - ‖w + 8‖ ^ 2 = 3 * (‖w‖ ^ 2 - 16) := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      have hz1 : ‖(2 * w + 4) / (w + 8)‖ = 1 := by
        rw [norm_div]
        have hpos : 0 < ‖w + 8‖ := norm_pos_iff.mpr hw8
        have heq : ‖2 * w + 4‖ = ‖w + 8‖ := by
          rw [hw'] at hidw
          nlinarith [norm_nonneg (2 * w + 4)]
        rw [heq, div_self hpos.ne']
      refine ⟨(2 * w + 4) / (w + 8), hz1, ?_⟩
      show 4 * (2 * ((2 * w + 4) / (w + 8)) - 1) / (2 - (2 * w + 4) / (w + 8)) = w
      rw [div_eq_iff (hden _ hz1.le)]
      have hc : (2 * w + 4) / (w + 8) * (w + 8) = 2 * w + 4 := div_mul_cancel₀ _ hw8
      linear_combination hc
    · intro z hz
      have hz' : (1 - 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 1) ∧ ¬ ‖z‖ = 1 := hz
      have hlt : ‖z‖ < 1 := lt_of_le_of_ne hz'.1.2 hz'.2
      have hb := hbig z (by linarith [hz'.1.1]) hz'.1.2
      show 1 < ‖M z‖ ∧ ‖M z‖ < 4
      exact ⟨by linarith [hb.1], hb.2.2.1 hlt⟩
    · intro z hz
      have hz' : 1 - 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := hz
      show AnalyticAt ℂ (fun z : ℂ => 4 * (2 * z - 1) / (2 - z)) z
      exact AnalyticAt.fun_div (by fun_prop) (by fun_prop) (hden z hz'.2)
    · refine ⟨fun w => (2 * w + 4) / (w + 8), ?_, ?_⟩
      · rintro w ⟨z, hz, rfl⟩
        have hz' : 1 - 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := hz
        have hb := hbig z (by linarith [hz'.1]) hz'.2
        have h8 : M z + 8 ≠ 0 := by
          intro h
          have h9 : M z = -8 := by linear_combination h
          rw [h9, norm_neg, Complex.norm_ofNat] at hb
          norm_num at hb
        exact AnalyticAt.fun_div (by fun_prop) (by fun_prop) h8
      · intro z hz
        have hz' : 1 - 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := hz
        have hb := hbig z (by linarith [hz'.1]) hz'.2
        have h8 : M z + 8 ≠ 0 := by
          intro h
          have h9 : M z = -8 := by linear_combination h
          rw [h9, norm_neg, Complex.norm_ofNat] at hb
          norm_num at hb
        have hm : M z * (2 - z) = 4 * (2 * z - 1) := div_mul_cancel₀ _ (hden z hz'.2)
        show (2 * M z + 4) / (M z + 8) = z
        rw [div_eq_iff h8]
        linear_combination hm
  have hdisj : Disjoint (id '' OMA.S_mo_412559.innerBand (1 / 2))
      (M '' OMA.S_mo_412559.outerBand (1 / 10)) := by
    rw [Set.disjoint_left]
    rintro w ⟨z, hz, rfl⟩ ⟨u, hu, hEq⟩
    have hz' : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + 1 / 2 := hz
    have hu' : 1 - 1 / 10 ≤ ‖u‖ ∧ ‖u‖ ≤ 1 := hu
    have hb := hbig u (by linarith [hu'.1]) hu'.2
    have hn : ‖M u‖ = ‖z‖ := congrArg norm hEq
    linarith [hb.1, hz'.2]
  let A : OMA.S_mo_412559.MarkedAnnulus 4 :=
    { innerWidth := 1 / 2, innerWidth_pos := by norm_num, outerWidth := 1 / 10,
      outerWidth_pos := by norm_num, outerWidth_lt_one := by norm_num, inner := id,
      outer := M, inner_collar := hinner, outer_collar := houter, disjoint_collars := hdisj }
  obtain ⟨_, _, B, ⟨c, b, hc, _, hBi, hBo⟩, F, _, _, _, _, _, _, _, _, hFa, _, d, hd, hdAi,
    hdAo, hdBi, hdBo, hFi, hFo⟩ := hmain 4 (by norm_num) A
  have hdAi' : d ≤ 1 / 2 := hdAi
  have hdAo' : d ≤ 1 / 10 := hdAo
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    norm_num at hc
  have hFeq : Set.EqOn F (fun z => c * z) (OMA.S_mo_412559.openAnnulus 4) := by
    have hn0 : ‖((1 + d / 2 : ℝ) : ℂ)‖ = 1 + d / 2 := Complex.norm_of_nonneg (by linarith)
    have hz0 : ((1 + d / 2 : ℝ) : ℂ) ∈ OMA.S_mo_412559.openAnnulus 4 := by
      show 1 < ‖((1 + d / 2 : ℝ) : ℂ)‖ ∧ ‖((1 + d / 2 : ℝ) : ℂ)‖ < 4
      rw [hn0]
      constructor <;> linarith
    refine hFa.eqOn_of_preconnected_of_eventuallyEq (fun z _ => by fun_prop) hpc hz0 ?_
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds _ (half_pos hd)) fun z hz => ?_
    have hz' : ‖z - ((1 + d / 2 : ℝ) : ℂ)‖ < d / 2 := by rw [← dist_eq_norm]; exact hz
    have e1 := norm_sub_norm_le z ((1 + d / 2 : ℝ) : ℂ)
    have e2 := norm_sub_norm_le ((1 + d / 2 : ℝ) : ℂ) z
    rw [norm_sub_rev] at e2
    have hzb' : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + d := by constructor <;> linarith
    have hzb : z ∈ OMA.S_mo_412559.innerBand d := hzb'
    have hzB : z ∈ OMA.S_mo_412559.innerBand B.innerWidth := by
      show 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + B.innerWidth
      constructor <;> linarith [hzb'.1, hzb'.2]
    have h1 : F z = B.inner z := hFi hzb
    exact h1.trans (hBi hzB)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 - d / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith
  have key : ∀ z : ℂ, ‖z‖ = r → c * M z = b * z := by
    intro z hzr
    have hzA : z ∈ OMA.S_mo_412559.outerBand d := by
      show 1 - d ≤ ‖z‖ ∧ ‖z‖ ≤ 1
      rw [hzr]
      constructor <;> linarith
    have hzB : z ∈ OMA.S_mo_412559.outerBand B.outerWidth := by
      show 1 - B.outerWidth ≤ ‖z‖ ∧ ‖z‖ ≤ 1
      rw [hzr]
      constructor <;> linarith
    have hMz := hbig z (by rw [hzr]; linarith) (by rw [hzr]; linarith)
    have hMA : M z ∈ OMA.S_mo_412559.openAnnulus 4 := by
      show 1 < ‖M z‖ ∧ ‖M z‖ < 4
      exact ⟨by linarith [hMz.1], hMz.2.2.1 (by rw [hzr]; linarith)⟩
    have e1 : F (M z) = B.outer z := hFo hzA
    have e2 : F (M z) = c * M z := hFeq hMA
    have e3 : B.outer z = b * z := hBo hzB
    rw [← e2, e1, e3]
  have k1 := key (r : ℂ) (Complex.norm_of_nonneg hr0.le)
  have k2 := key (-(r : ℂ)) (by rw [norm_neg, Complex.norm_of_nonneg hr0.le])
  have hsum : c * (M r + M (-r)) = 0 := by
    rw [mul_add, k1, k2]
    ring
  have hsum' : M r + M (-r) = 0 := (mul_eq_zero.mp hsum).resolve_left hc0
  have m1 : M r * (2 - r) = 4 * (2 * r - 1) :=
    div_mul_cancel₀ _ (hden _ (by rw [Complex.norm_of_nonneg hr0.le]; linarith))
  have m2 : M (-r) * (2 - -r) = 4 * (2 * -r - 1) :=
    div_mul_cancel₀ _ (hden _ (by rw [norm_neg, Complex.norm_of_nonneg hr0.le]; linarith))
  have hsq : (r : ℂ) ^ 2 = 1 := by
    linear_combination (1 / 16) * ((4 - (r : ℂ) ^ 2) * hsum' - (2 + (r : ℂ)) * m1
      - (2 - (r : ℂ)) * m2)
  have hsqR : r ^ 2 = 1 := by exact_mod_cast hsq
  nlinarith
