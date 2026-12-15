import OMAStatements.S_mo_427459
import Mathlib

/-!
Integrate a compactly supported divergence and complete a square in each
coordinate. Hyperbolic square integrability controls the cutoff errors.
For existence take a power of the real part of the Cayley transform.
-/

open OMA.S_mo_427459 MeasureTheory Filter Topology InnerProductSpace Complex Real.smoothTransition in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_427459.main := by
  intro μ κ
  have op : IsOpen D := Metric.isOpen_ball
  let δ := fun z : ℂ => 1 - ‖z‖ ^ 2
  have mem (z : ℂ) : z ∈ D ↔ ‖z‖ < 1 := by simp [D]
  have pos (z : ℂ) (hz : z ∈ D) : 0 < δ z := by
    unfold δ
    nlinarith [(mem z).mp hz, norm_nonneg z]
  let d := fun (f : ℂ → ℝ) (v z : ℂ) => fderiv ℝ f z v
  have dc (f : ℂ → ℝ) (v z : ℂ) (hf : ContDiffAt ℝ 2 f z) :
      ContDiffAt ℝ 1 (d f v) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have lap (f : ℂ → ℝ) (z : ℂ) (hf : ContDiffAt ℝ 2 f z) :
      Laplacian.laplacian f z = d (d f 1) 1 z + d (d f I) I z := by
    have H (v : ℂ) : d (d f v) v z = fderiv ℝ (fderiv ℝ f) z v v := by
      unfold d
      rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero) (differentiableAt_const _)]
      simp
    rw [H, H, laplacian_eq_iteratedFDeriv_complexPlane]
    simp [iteratedFDeriv_two_apply]
  have intZero (F : ℂ → ℝ) (v : ℂ) (hc : ContDiff ℝ 1 F) (hs : HasCompactSupport F)
      (ht : tsupport F ⊆ D) :
      Integrable (d F v) ∧ (∫ z in D, d F v z) = 0 := by
    have hi : Integrable (d F v) :=
      ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hs.fderiv_apply ℝ v)
    refine ⟨hi, ?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      show d F v x = 0 by simp [d, fderiv_of_notMem_tsupport ℝ (mt (@ht x) hx)])]
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : ℂ => (1 : ℝ)) (g := F) (v := v)
      (by simp) (by simpa [d] using hi)
      (by simpa using hc.continuous.integrable_of_hasCompactSupport hs)
      (fun _ _ => differentiableAt_const _) (fun x _ => hc.differentiable one_ne_zero x)
    simpa [d] using h
  have uniq (u : ℂ → ℝ) (hu : ContDiffOn ℝ 2 u D) (hl : MemLp u 2 hypVol)
      (he : ∀ z ∈ D, hypLap u z = μ ^ 2 * u z) : ∀ z ∈ D, u z = 0 := by
    have uc (z : ℂ) (hz : z ∈ D) := hu.contDiffAt (op.mem_nhds hz)
    let W := fun z => 4 / δ z ^ 2 * u z ^ 2
    have wi : IntegrableOn W D := by
      have h := hl.integrable_sq
      unfold hypVol at h
      rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at h
      unfold IntegrableOn W δ
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (4 : ℝ) / (1 - ‖_‖ ^ 2) ^ 2),
        smul_eq_mul] using h
    have wle (z : ℂ) (hz : z ∈ D) : u z ^ 2 ≤ W z := by
      have hp := pos z hz
      have h1 : δ z ≤ 1 := sub_le_self _ (sq_nonneg _)
      exact le_mul_of_one_le_left (sq_nonneg _) ((le_div_iff₀ (by positivity : 0 < δ z ^ 2)).2
        (by nlinarith))
    have ui : IntegrableOn (fun z => u z ^ 2) D :=
      wi.mono' ((hu.continuousOn.pow 2).aestronglyMeasurable op.measurableSet)
        (by filter_upwards [ae_restrict_mem op.measurableSet] with z hz
            simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u z))] using wle z hz)
    let S := Real.smoothTransition
    have sc : ContDiff ℝ 1 S := Real.smoothTransition.contDiff
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (sc.continuous_fderiv one_ne_zero).continuousOn
    let B := fun (n : ℕ) (z : ℂ) =>
      if 2 < (n : ℝ) * δ z then u z ^ 2 / 2 else -(8 * M ^ 2) * W z
    have bi (n : ℕ) : IntegrableOn (B n) D := by
      have hd : Continuous δ := by unfold δ; fun_prop
      let E := {z | 2 < (n : ℝ) * δ z}
      have me : MeasurableSet E := measurableSet_lt measurable_const (measurable_const.mul hd.measurable)
      classical
      have hi := Integrable.piecewise (s := E) me (ui.div_const 2).integrableOn
        (wi.const_mul (-(8 * M ^ 2))).integrableOn
      refine hi.congr (Eventually.of_forall fun z => ?_)
      simp only [Set.piecewise, E, Set.mem_ofPred_eq, B]
    have bound (n : ℕ) : (∫ z in D, B n z) ≤ 0 := by
      let g := fun z => (n : ℝ) * δ z - 1
      let χ := S ∘ g
      have gc : ContDiff ℝ 1 g := by
        exact (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).sub contDiff_const
      have cc : ContDiff ℝ 1 χ := sc.comp gc
      let F := fun (L : ℂ →L[ℝ] ℝ) (v z : ℂ) =>
        χ z * χ z * (u z * d u v z + L z * u z * u z * (2 : ℝ)⁻¹)
      have good (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
          Integrable (d (F L v) v) ∧ (∫ z in D, d (F L v) v z) = 0 := by
        have sub : tsupport (F L v) ⊆ {z | 0 ≤ g z} := by
          refine closure_minimal ?_ (isClosed_le continuous_const gc.continuous)
          intro z hz
          change 0 ≤ g z
          by_contra! h
          exact hz (by simp [F, χ, S, zero_of_nonpos h.le])
        have hd : tsupport (F L v) ⊆ D := by
          intro z hz
          rw [mem]
          have hg : 0 ≤ (n : ℝ) * (1 - ‖z‖ ^ 2) - 1 := sub hz
          by_contra! h
          linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
            (show 1 - ‖z‖ ^ 2 ≤ 0 by nlinarith)]
        apply intZero _ _ _ _ hd
        · rw [contDiff_iff_contDiffAt]
          intro z
          by_cases h : z ∈ tsupport (F L v)
          · have a := (uc z (hd h)).of_le (m := 1) (by norm_num)
            have b := dc u v z (uc z (hd h))
            unfold F
            fun_prop
          · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)
        · exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
            (hd.trans Metric.ball_subset_closedBall)
      have a := good reCLM 1
      have b := good imCLM I
      rw [← show (∫ z in D, d (F reCLM 1) 1 z + d (F imCLM I) I z) = 0 by
        rw [integral_add a.1.integrableOn b.1.integrableOn, a.2, b.2, add_zero]]
      apply setIntegral_mono_on (bi n) (a.1.add b.1).integrableOn op.measurableSet
      intro z hz
      have uz := uc z hz
      have du := uz.differentiableAt two_ne_zero
      have cx := cc.differentiable one_ne_zero z
      have calcF (L : ℂ →L[ℝ] ℝ) (v : ℂ) (hv : L v = 1) (hlv : (L z)^2 ≤ 1) :
          χ z ^ 2 * u z ^ 2 / 4 - (d χ v z)^2 * u z ^ 2 +
            χ z ^ 2 * u z * d (d u v) v z ≤ d (F L v) v z := by
        have dd := (dc u v z uz).differentiableAt one_ne_zero
        have eq : d (F L v) v z =
            2 * χ z * d χ v z * (u z * d u v z + L z * u z * u z * (2 : ℝ)⁻¹) +
              χ z ^ 2 * ((d u v z)^2 + u z * d (d u v) v z +
                (u z ^ 2 + 2 * L z * u z * d u v z) / 2) := by
          have H : HasFDerivAt (F L v) _ z :=
            (cx.hasFDerivAt.mul cx.hasFDerivAt).mul ((du.hasFDerivAt.mul dd.hasFDerivAt).add
              (((L.hasFDerivAt.mul du.hasFDerivAt).mul du.hasFDerivAt).mul_const (2 : ℝ)⁻¹))
          change fderiv ℝ (F L v) z v = _
          rw [H.fderiv]
          simp [d, hv]
          ring
        rw [eq]
        linarith only [sq_nonneg (χ z * d u v z + χ z * L z * u z / 2 + d χ v z * u z),
          mul_nonneg (sq_nonneg (χ z * u z)) (sub_nonneg.mpr hlv)]
      have hnorm := (mem z).mp hz
      have r := calcF reCLM 1 (by simp) (by
        change z.re ^ 2 ≤ 1
        nlinarith [abs_le.mp (abs_re_le_norm z) |>.1, abs_le.mp (abs_re_le_norm z) |>.2])
      have i := calcF imCLM I (by simp) (by
        change z.im ^ 2 ≤ 1
        nlinarith [abs_le.mp (abs_im_le_norm z) |>.1, abs_le.mp (abs_im_le_norm z) |>.2])
      have hp := pos z hz
      have hE := he z hz
      unfold hypLap at hE
      rw [lap u z uz] at hE
      have sign : 0 ≤ χ z ^ 2 * u z * (d (d u 1) 1 z + d (d u I) I z) := by
        apply nonneg_of_mul_nonneg_right _ (show 0 < (1 - ‖z‖ ^ 2) ^ 2 / 4 from
          div_pos (sq_pos_of_pos hp) (by norm_num))
        calc
          _ ≤ χ z ^ 2 * μ ^ 2 * u z ^ 2 := by positivity
          _ = _ := by linear_combination -χ z ^ 2 * u z * hE
      apply le_trans _ (add_le_add r i)
      change B n z ≤ _
      unfold B
      split
      · rename_i h
        have ev : χ =ᶠ[𝓝 z] fun _ => 1 := by
          filter_upwards [gc.continuous.continuousAt.eventually
            (Ioi_mem_nhds (show 1 < g z by unfold g; linarith))] with y hy
          exact one_of_one_le (le_of_lt hy)
        have eq (v : ℂ) : d χ v z = 0 := by simp [d, ev.fderiv_eq]
        rw [eq, eq]
        linarith only [sign, congrArg (fun t : ℝ => t ^ 2 * u z ^ 2) ev.eq_of_nhds]
      · rename_i h
        have gm : g z ∈ Set.Icc (-1 : ℝ) 1 := by
          unfold g
          exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le], by linarith⟩
        have ms := hM _ gm
        have mp := (norm_nonneg _).trans ms
        have est (v : ℂ) (hv : ‖v‖ = 1) : (d χ v z)^2 * u z ^ 2 ≤ 4 * M ^ 2 * W z := by
          have hg : fderiv ℝ g z v = (n : ℝ) * (-(2 * inner ℝ z v)) := by
            have hd := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub (1 : ℝ)).const_mul
              (n : ℝ)).sub_const 1
            unfold g δ
            rw [hd.fderiv]
            simp only [smul_apply, neg_apply, add_apply, innerSL_apply_apply, smul_eq_mul, two_smul, two_mul]
          have he' : ‖d χ v z‖ ≤ M * ((n : ℝ) * 2) := by
            unfold d χ
            rw [fderiv_comp z (sc.differentiable one_ne_zero _) (gc.differentiable one_ne_zero _),
              ContinuousLinearMap.comp_apply, hg]
            apply le_trans (ContinuousLinearMap.le_of_opNorm_le _ ms _)
            rw [norm_mul, Real.norm_natCast, norm_neg, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
            have hh := norm_inner_le_norm (𝕜 := ℝ) z v
            rw [hv, mul_one] at hh
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (by linarith : 2 * ‖inner ℝ z v‖ ≤ 2) (Nat.cast_nonneg _)) mp
          have he'' : |d χ v z| * δ z ≤ 4 * M := by
            rw [Real.norm_eq_abs] at he'
            nlinarith only [mul_le_mul_of_nonneg_right he' hp.le,
              mul_le_mul_of_nonneg_left (le_of_not_gt h) mp]
          unfold W
          rw [← mul_assoc (4 * M ^ 2), ← mul_div_assoc]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          rw [le_div_iff₀ (by positivity)]
          have t := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hp.le) he'' 2
          rw [mul_pow, sq_abs] at t
          linarith only [t]
        linarith only [sign, est 1 (by simp), est I (by simp), mul_nonneg (sq_nonneg (χ z)) (sq_nonneg (u z))]
    have lim : Tendsto (fun n => ∫ z in D, B n z) atTop (𝓝 (∫ z in D, u z ^ 2 / 2)) := by
      apply tendsto_integral_of_dominated_convergence (fun z => (1 + 8 * M ^ 2) * W z)
        (fun n => (bi n).aestronglyMeasurable) (wi.const_mul _)
      · intro n
        filter_upwards [ae_restrict_mem op.measurableSet] with z hz
        have hw := wle z hz
        have hw' := (sq_nonneg _).trans hw
        rw [Real.norm_eq_abs, abs_le]
        unfold B
        split <;> constructor <;> nlinarith [mul_nonneg (sq_nonneg M) hw']
      · filter_upwards [ae_restrict_mem op.measurableSet] with z hz
        apply tendsto_const_nhds.congr'
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / δ z))]
          with n hn
        exact (if_pos ((div_lt_iff₀ (pos z hz)).mp hn)).symm
    have hz0 := integral_eq_zero_iff_of_nonneg_ae
      (μ := volume.restrict D) (Eventually.of_forall (show ∀ z, 0 ≤ u z ^ 2 / 2 from fun z => by positivity))
      (ui.div_const 2)
    have hzero := hz0.mp (le_antisymm (le_of_tendsto lim (Eventually.of_forall bound))
      (integral_nonneg (fun z => by positivity)))
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (g := fun _ => 0) ?_ op hu.continuousOn continuousOn_const
    filter_upwards [hzero] with z hz
    change u z ^ 2 / 2 = 0 at hz
    exact show u z = 0 by nlinarith
  constructor
  · intro f g hf hg lf lg ef eg z hz
    apply sub_eq_zero.mp
    refine uniq (f - g) (hf.sub hg) (lf.sub lg) ?_ z hz
    intro w hw
    unfold hypLap
    rw [(hf.contDiffAt (op.mem_nhds hw)).laplacian_sub (hg.contDiffAt (op.mem_nhds hw)),
      Pi.sub_apply]
    have a := ef w hw
    have b := eg w hw
    unfold hypLap at a b
    linarith
  let s := (1 + Real.sqrt (1 + 4 * μ ^ 2)) / 2
  have se : s * (s - 1) = μ ^ 2 := by
    unfold s
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + 4 * μ ^ 2 by positivity)]
  let A := fun z : ℂ => (1 + z) / (1 - z)
  let P := fun z => (A z).re
  have nz (z : ℂ) (hz : z ∈ D) : 1 - z ≠ 0 := by
    intro h
    have := (mem z).mp hz
    rw [← sub_eq_zero.mp h, norm_one] at this
    exact lt_irrefl _ this
  have pe (z : ℂ) : P z = δ z / ‖1 - z‖ ^ 2 := by
    simp [P, A, Complex.div_re, δ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have pp (z : ℂ) (hz : z ∈ D) : 0 < P z := by
    rw [pe]
    exact div_pos (pos z hz) (sq_pos_of_pos (norm_pos_iff.mpr (nz z hz)))
  have aa (z : ℂ) (hz : z ∈ D) : AnalyticAt ℂ A z :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) (nz z hz)
  let h := fun z => P z ^ s
  have hc : ContDiffOn ℝ ∞ h D := by
    intro z hz
    have ha : ContDiffAt ℂ ∞ A z := (aa z hz).contDiffAt
    have pc : ContDiffAt ℝ ∞ P z := reCLM.contDiff.contDiffAt.comp z (ha.restrict_scalars ℝ)
    exact (pc.rpow_const_of_ne (pp z hz).ne').contDiffWithinAt
  have hc2 : ContDiffOn ℝ 2 h D := hc.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have he : ∀ z ∈ D, hypLap h z = μ ^ 2 * h z := by
    intro z hz
    have pz := pp z hz
    have ph : HarmonicAt P z := (aa z hz).harmonicAt_re
    have pd := ph.1.differentiableAt two_ne_zero
    have pl := ph.2.eq_of_nhds
    rw [lap P z ph.1] at pl
    change d (d P 1) 1 z + d (d P I) I z = 0 at pl
    have grad : δ z ^ 2 / 4 * (d P 1 z ^ 2 + d P I z ^ 2) = P z ^ 2 := by
      let q := 2 / (1 - z) ^ 2
      have ha : HasDerivAt A q z := by
        rw [show q = (1 * (1 - z) - (1 + z) * (-1)) / (1 - z) ^ 2 by unfold q; ring]
        exact ((hasDerivAt_id' z).const_add (1 : ℂ)).div
          ((hasDerivAt_id' z).const_sub (1 : ℂ)) (nz z hz)
      have dr (v : ℂ) : d P v z = (v * q).re := by
        have hp : HasFDerivAt P _ z :=
          reCLM.hasFDerivAt.comp z (ha.hasFDerivAt.restrictScalars ℝ)
        unfold d
        rw [hp.fderiv]
        simp
      rw [dr, dr, one_mul, I_mul_re, neg_sq, show q.re ^ 2 + q.im ^ 2 = ‖q‖ ^ 2 by
        linarith [Complex.sq_norm_sub_sq_re q], pe]
      unfold q
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      ring
    have second (v : ℂ) : d (d h v) v z =
        s * (s - 1) * P z ^ (s - 1 - 1) * (d P v z)^2 +
          s * P z ^ (s - 1) * d (d P v) v z := by
      have ev : d h v =ᶠ[𝓝 z] fun y => s * P y ^ (s - 1) * d P v y := by
        filter_upwards [op.mem_nhds hz] with y hy
        have py : HarmonicAt P y := (aa y hy).harmonicAt_re
        unfold d h
        rw [((py.1.differentiableAt two_ne_zero).hasFDerivAt.rpow_const
          (p := s) (Or.inl (pp y hy).ne')).fderiv]
        simp
      have rp := pd.hasFDerivAt.rpow_const (p := s - 1) (Or.inl pz.ne')
      change fderiv ℝ (d h v) z v = _
      have H : HasFDerivAt (fun y => s * P y ^ (s - 1) * d P v y) _ z :=
        (rp.const_mul s).mul ((dc P v z ph.1).differentiableAt one_ne_zero).hasFDerivAt
      rw [ev.fderiv_eq, H.fderiv]
      simp [d]
      ring
    unfold hypLap
    rw [lap h z (hc2.contDiffAt (op.mem_nhds hz)), second, second]
    have poweq : P z ^ (s - 1 - 1) * P z ^ 2 = h z := by
      rw [← Real.rpow_natCast, ← Real.rpow_add pz]
      norm_num [h, show s - 1 - 1 + 2 = s by ring]
    change δ z ^ 2 / 4 * _ = _
    rw [← se, ← poweq]
    linear_combination s * (s - 1) * P z ^ (s - 1 - 1) * grad +
      (δ z ^ 2 / 4 * s * P z ^ (s - 1)) * pl
  have h0 : (0 : ℂ) ∈ D := (mem 0).mpr (by simp)
  have hn : h 0 ≠ 0 := (Real.rpow_pos_of_pos (pp 0 h0) s).ne'
  refine ⟨h, hc, ⟨0, h0, hn⟩, fun hl => hn (uniq h hc2 hl he 0 h0), he, ?_⟩
  intro f hf ef t z hz
  have a := hf.contDiffAt (op.mem_nhds hz)
  have b := hc2.contDiffAt (op.mem_nhds hz)
  change hypLap (f + t • h) z = _
  unfold hypLap
  have bt : ContDiffAt ℝ 2 (t • h) z := b.const_smul t
  rw [a.laplacian_add bt, laplacian_smul t b, smul_eq_mul]
  have e := ef z hz
  have j := he z hz
  unfold hypLap at e j
  linear_combination e + t * j
