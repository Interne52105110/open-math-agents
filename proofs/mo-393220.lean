import OMAStatements.S_mo_393220
import Mathlib

/-!
Use a Gaussian reference measure and a scalar weight with infinite integral
on every open interval. Every normalized compactly supported smooth test
then has infinite energy. Conditioning on a region of bounded weight gives
finite entropy and positive cost, contradicting the bound for large beta.
-/

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_393220 in
open scoped ENNReal Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393220.main) := by
  classical
  intro claim
  let μ := gaussianReal 0 1
  have ac : μ ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have ca : volume ≪ μ := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ
  let a (n : ℕ) := u (Nat.unpair n).1
  let S (n : ℕ) := Ioo (a n) (a n + (2⁻¹ : ℝ)^n)
  have spos (n : ℕ) : μ (S n) ≠ 0 := by
    intro h
    exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr
      (show a n < a n + (2⁻¹ : ℝ)^n by exact lt_add_of_pos_right _ (by positivity)))).ne' (ca h)
  let H (n : ℕ) := (n : ℝ≥0∞) / μ (S n)
  let W (x : ℝ) := ⨆ n, (S n).indicator (fun _ => H n) x
  have wm : Measurable W :=
    Measurable.iSup fun _ => measurable_const.indicator measurableSet_Ioo
  have wf : ∀ᵐ x ∂μ, W x ≠ ∞ := by
    have hs : (∑' n, volume (S n)) ≠ ∞ := by
      simp only [S, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_pow (by norm_num :
        (0 : ℝ) ≤ 2⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_ofNat, ENNReal.tsum_geometric_two]
      norm_num
    apply ac.ae_le
    filter_upwards [ae_eventually_notMem hs] with x hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx
    have bound : W x ≤ ∑ n ∈ Finset.range N, H n := by
      apply iSup_le
      intro n
      by_cases hn : x ∈ S n
      · rw [indicator_of_mem hn]
        exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr
          (lt_of_not_ge fun h => hN n h hn))
      · rw [indicator_of_notMem hn]
        exact zero_le
    exact (lt_of_le_of_lt bound (ENNReal.sum_lt_top.mpr fun n _ =>
      ENNReal.div_lt_top (by simp) (spos n))).ne
  let b (x : ℝ) := 1 + (W x).toReal
  have bm : Measurable b := measurable_const.add wm.ennreal_toReal
  have bp (x : ℝ) : 0 < b x := by unfold b; positivity
  let B (x : ℝ) : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun v => b x * v
      invFun := fun v => v / b x
      left_inv := fun v => mul_div_cancel_left₀ v (bp x).ne'
      right_inv := fun v => mul_div_cancel₀ v (bp x).ne'
      map_add' := fun v w => mul_add _ v w
      map_smul' := fun c v => mul_left_comm _ c v
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have energy (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
      (hn : (∫ x, f x ^ 2 ∂μ) = 1) :
      (∫⁻ x, ENNReal.ofReal (‖B x (gradient f x)‖ ^ 2) ∂μ) = ∞ := by
    have ex : ∃ x, deriv f x ≠ 0 := by
      by_contra! h
      have hcomp : IsCompact (tsupport f) := hc
      obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hcomp.ne_univ
      have hy' : f y = 0 := by
        by_contra hne
        exact hy (subset_closure (show y ∈ Function.support f from hne))
      have hz (x : ℝ) : f x = 0 := (is_const_of_deriv_eq_zero
        (hf.differentiable one_ne_zero) h x y).trans hy'
      simp [hz] at hn
    obtain ⟨x, hx⟩ := ex
    let c := |deriv f x| / 2
    have cp : 0 < c := by unfold c; positivity
    let U := {y | c < |deriv f y|}
    have ho : IsOpen U := isOpen_lt continuous_const hf.continuous_deriv_one.abs
    obtain ⟨i, hi⟩ := hu.exists_mem_open ho ⟨x, half_lt_self (abs_pos.mpr hx)⟩
    obtain ⟨δ, hd, hδ⟩ := Metric.isOpen_iff.mp ho _ hi
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).eventually (gt_mem_nhds hd)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ht
    by_contra hfin
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt
      (show ENNReal.ofReal (c^2) ≠ 0 by positivity) hfin
    let n := Nat.pair i (N + m)
    have hnm : N + m ≤ n := Nat.right_le_pair _ _
    have sub : S n ⊆ U := by
      intro y hy
      apply hδ
      rw [Metric.mem_ball, Real.dist_eq, show u i = a n by simp [a, n],
        abs_of_pos (sub_pos.mpr hy.1)]
      exact lt_trans (sub_lt_iff_lt_add'.mpr hy.2) (hN n (by omega))
    apply hm.not_ge
    calc
      _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (c^2) :=
        by gcongr; omega
      _ = (H n * ENNReal.ofReal (c^2)) * μ (S n) := by
        rw [mul_right_comm (H n), show H n * μ (S n) = n from
          ENNReal.div_mul_cancel (spos n) (measure_ne_top _ _)]
      _ ≤ _ := by
        rw [← lintegral_indicator_const (μ := μ) (show MeasurableSet (S n) from measurableSet_Ioo)]
        apply lintegral_mono_ae
        filter_upwards [wf] with y hy
        by_cases h : y ∈ S n
        · rw [indicator_of_mem h]
          have hw : H n ≤ W y := le_iSup_of_le n (by rw [indicator_of_mem h])
          have hb : (W y).toReal ≤ b y ^ 2 := by
            unfold b
            nlinarith [ENNReal.toReal_nonneg (a := W y)]
          have hg : c < |deriv f y| := sub h
          calc
            _ ≤ ENNReal.ofReal (b y ^ 2) * ENNReal.ofReal (c^2) := by
              gcongr
              exact hw.trans ((ENNReal.ofReal_toReal hy).symm.le.trans (ENNReal.ofReal_le_ofReal hb))
            _ ≤ _ := by
              rw [← ENNReal.ofReal_mul (sq_nonneg _), gradient_eq_deriv']
              change ENNReal.ofReal _ ≤ ENNReal.ofReal (‖b y * deriv f y‖ ^ 2)
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bp y), mul_pow]
              gcongr
        · rw [indicator_of_notMem h]
          exact zero_le
  have lsi (β : ℝ) (hp : 0 < β) : weightedLSI μ B β := by
    intro h _ _ _ _ f hf hc hn _
    simp only [fun n => energy (f n) (hf n) (hc n) (hn n),
      ENNReal.mul_top (show ENNReal.ofReal (2/β) ≠ 0 by positivity), liminf_const, le_top]
  let T (n : ℕ) := {x : ℝ | x < 0 ∧ b x ≤ n}
  have ht : μ (⋃ n, T n) ≠ 0 := by
    intro h
    have sub : Ioo (-1 : ℝ) 0 ⊆ ⋃ n, T n := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt (b x)
      exact mem_iUnion.mpr ⟨n, hx.2, hn.le⟩
    exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by norm_num : (-1 : ℝ) < 0))).ne'
      (measure_mono_null sub (ca h))
  obtain ⟨N, hN⟩ := exists_measure_pos_of_not_measure_iUnion_null ht
  have tm : MeasurableSet (T N) :=
    measurableSet_Iio.inter (measurableSet_le bm measurable_const)
  let r := (μ (T N))⁻¹
  let ρ := r • μ.restrict (T N)
  have pr : IsProbabilityMeasure ρ := by
    constructor
    rw [show ρ = r • μ.restrict (T N) from rfl, Measure.smul_apply,
      Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hN.ne' (measure_ne_top _ _)
  have ra : ρ ≪ μ := Measure.absolutelyContinuous_restrict.smul_left r
  have rt : ∀ᵐ x ∂ρ, x ∈ T N :=
    (Measure.smul_absolutelyContinuous (c := r)).ae_le (ae_restrict_mem tm)
  have kl : InformationTheory.klDiv ρ μ ≠ ∞ := by
    apply InformationTheory.klDiv_ne_top ra
    apply (integrable_const (Real.log r.toReal)).congr
    have hr : r ≠ ∞ := ENNReal.inv_ne_top.mpr hN.ne'
    filter_upwards [rt, ra.ae_eq (Measure.rnDeriv_smul_left_of_ne_top
      (μ.restrict (T N)) μ hr), ra.ae_eq (Measure.rnDeriv_restrict_self μ tm)] with x hx h1 h2
    change Real.log r.toReal = Real.log (((r • μ.restrict (T N)).rnDeriv μ x).toReal)
    rw [h1, Pi.smul_apply, h2, indicator_of_mem hx, Pi.one_apply, smul_eq_mul, mul_one]
  let d := ((N : ℝ) + 1)⁻¹
  have dp : 0 < d := by unfold d; positivity
  have cp : cost B ρ μ ≠ 0 := by
    have hp : μ (Ioi 1) ≠ 0 := fun h =>
      (isOpen_Ioi.measure_pos volume (nonempty_Ioi : (Ioi (1 : ℝ)).Nonempty)).ne' (ca h)
    apply ne_of_gt
    refine lt_of_lt_of_le (show 0 < ENNReal.ofReal (d^2) * μ (Ioi 1) from
      ENNReal.mul_pos (by positivity) hp) ?_
    unfold cost
    refine le_iInf fun γ => le_iInf fun h1 => le_iInf fun h2 => ?_
    have ht' : ∀ᵐ z ∂γ, z.1 ∈ T N := by
      apply ae_of_ae_map measurable_fst.aemeasurable
      rwa [h1]
    rw [← h2, Measure.map_apply measurable_snd measurableSet_Ioi,
      ← lintegral_indicator_const (measurable_snd measurableSet_Ioi)]
    apply lintegral_mono_ae
    filter_upwards [ht'] with z hz
    by_cases h : z ∈ Prod.snd ⁻¹' Ioi (1 : ℝ)
    · rw [indicator_of_mem h]
      change 1 < z.2 at h
      change z.1 < 0 ∧ b z.1 ≤ N at hz
      change ENNReal.ofReal _ ≤ ENNReal.ofReal (‖(z.1 - z.2) / b z.1‖ ^ 2)
      have hd : d ≤ ‖(z.1 - z.2) / b z.1‖ := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (bp _), abs_of_neg (by linarith : z.1 - z.2 < 0),
          show d = 1 / ((N : ℝ) + 1) from (one_div _).symm]
        exact div_le_div₀ (by linarith) (by linarith) (bp _) (by linarith)
      gcongr
    · rw [indicator_of_notMem h]
      exact zero_le
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_pos_mul_gt cp kl
  obtain ⟨hnp, hn⟩ := hn
  have hp : 0 < (2 : ℝ) * n := by positivity
  have result := claim ℝ μ inferInstance ac B (fun v => bm.mul measurable_const)
    (fun x v w => by
      change inner ℝ (b x * v) w = inner ℝ v (b x * w)
      simp only [Real.inner_apply]
      ring) _ hp (lsi _ hp) ρ pr (ra.trans ac)
  rw [show 2 * (n : ℝ) / 2 = n by ring, ENNReal.ofReal_natCast] at result
  exact hn.not_ge result
