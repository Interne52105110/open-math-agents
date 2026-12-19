import OMAStatements.S_mo_194610
import Mathlib

/-!
Suppose B t = integral of G over (0, t] for t up to T, almost surely, with G in L2(P; L2(0,T)).
On a subinterval (a, b] Cauchy-Schwarz gives |B b - B a|^2 <= (b - a) * int_(a,b] |G|^2, and
E |B b - B a|^2 = b - a (the increment is centred Gaussian with variance b - a). Hence
E int_(a,b] |G|^2 >= 1 for every subinterval. Cutting (0, T] into N equal pieces and summing,
N <= E int_(0,T] |G|^2 = E |G|^2, which is finite: contradiction for N large.
-/

open MeasureTheory ProbabilityTheory NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_194610.main := by
  rintro Ω _ P B hB T hT ⟨G, hG, hrep⟩
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hE : ∀ {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E] (f : α → E)
      (μ : Measure α), eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    intro α E _ _ f μ
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero
    simpa using h
  have hfin : ∫⁻ ω, ‖G ω‖ₑ ^ 2 ∂P < ⊤ := by
    rw [← hE]
    exact ENNReal.pow_lt_top hG.eLpNorm_lt_top
  have hnorm : ∀ ω, ‖G ω‖ₑ ^ 2 = ∫⁻ x in Set.Ioc (0 : ℝ) T, ‖G ω x‖ₑ ^ 2 := by
    intro ω
    rw [Lp.enorm_def, hE]
  have hfm : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hint : ∀ ω, ∀ b : ℝ≥0, b ≤ T → IntervalIntegrable (G ω) volume 0 b := by
    intro ω b hb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le b.coe_nonneg]
    exact IntegrableOn.mono_set ((Lp.memLp (G ω)).integrable one_le_two)
      (Set.Ioc_subset_Ioc le_rfl (NNReal.coe_le_coe.mpr hb))
  have step : ∀ a b : ℝ≥0, a ≤ b → b ≤ T →
      ENNReal.ofReal ((b : ℝ) - a) ≤
        ENNReal.ofReal ((b : ℝ) - a) * ∫⁻ ω, (∫⁻ x in Set.Ioc (a : ℝ) b, ‖G ω x‖ₑ ^ 2) ∂P := by
    intro a b hab hbT
    have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.mpr hab
    have hbT' : (b : ℝ) ≤ T := NNReal.coe_le_coe.mpr hbT
    have hlaw := hB.hasLaw_sub b a
    have hmean : P[B b - B a] = 0 := by
      rw [hlaw.integral_eq, integral_id_gaussianReal]
    have hvar : Var[B b - B a; P] = (b : ℝ) - a := by
      rw [hlaw.variance_eq, variance_id_gaussianReal, coe_nndist, Real.dist_eq]
      exact abs_of_nonneg (sub_nonneg.mpr hab')
    have hev : ∫⁻ ω, ‖B b ω - B a ω‖ₑ ^ 2 ∂P = ENNReal.ofReal ((b : ℝ) - a) := by
      rw [← hvar, ProbabilityTheory.ofReal_variance hlaw.hasGaussianLaw.memLp_two,
        ProbabilityTheory.evariance, hmean]
      simp only [Pi.sub_apply, sub_zero]
    have hm : (ENNReal.ofReal ((b : ℝ) - a) ^ (1 / 2 : ℝ)) ^ 2 = ENNReal.ofReal ((b : ℝ) - a) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / 2 := by norm_num
    calc ENNReal.ofReal ((b : ℝ) - a) = ∫⁻ ω, ‖B b ω - B a ω‖ₑ ^ 2 ∂P := hev.symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((b : ℝ) - a) *
            (∫⁻ x in Set.Ioc (a : ℝ) b, ‖G ω x‖ₑ ^ 2) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hrep] with ω hω
        have hdiff : B b ω - B a ω = ∫ x in (a : ℝ)..(b : ℝ), G ω x := by
          rw [hω b hbT, hω a (hab.trans hbT),
            intervalIntegral.integral_interval_sub_left (hint ω b hbT) (hint ω a (hab.trans hbT))]
        rw [hdiff, intervalIntegral.integral_of_le hab']
        have hsm : AEStronglyMeasurable (G ω) (volume.restrict (Set.Ioc (a : ℝ) b)) :=
          (Lp.aestronglyMeasurable (G ω)).mono_set (Set.Ioc_subset_Ioc a.coe_nonneg hbT')
        have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hsm
        rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ, Real.volume_Ioc,
          hexp] at hcmp
        calc ‖∫ x in Set.Ioc (a : ℝ) b, G ω x‖ₑ ^ 2
            ≤ (∫⁻ x in Set.Ioc (a : ℝ) b, ‖G ω x‖ₑ) ^ 2 :=
              pow_le_pow_left₀ zero_le (enorm_integral_le_lintegral_enorm _) 2
          _ ≤ (eLpNorm (G ω) 2 (volume.restrict (Set.Ioc (a : ℝ) b)) *
                ENNReal.ofReal ((b : ℝ) - a) ^ (1 / 2 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ zero_le hcmp 2
          _ = ENNReal.ofReal ((b : ℝ) - a) * ∫⁻ x in Set.Ioc (a : ℝ) b, ‖G ω x‖ₑ ^ 2 := by
              rw [mul_pow, hE, hm, mul_comm]
      _ = ENNReal.ofReal ((b : ℝ) - a) *
            ∫⁻ ω, (∫⁻ x in Set.Ioc (a : ℝ) b, ‖G ω x‖ₑ ^ 2) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  obtain ⟨N, hN⟩ := exists_nat_gt (∫⁻ ω, ‖G ω‖ₑ ^ 2 ∂P).toReal
  have hN0 : 0 < N := by exact_mod_cast ENNReal.toReal_nonneg.trans_lt hN
  have hN0' : (N : ℝ≥0) ≠ 0 := by exact_mod_cast hN0.ne'
  have hh : 0 < T / N := div_pos hT (by exact_mod_cast hN0)
  let t : ℕ → ℝ≥0 := fun k => k * (T / N)
  have ht_le : ∀ k ≤ N, t k ≤ T := by
    intro k hk
    calc t k = k * (T / N) := rfl
      _ ≤ N * (T / N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (zero_le)
      _ = T := by rw [mul_comm]; exact div_mul_cancel₀ T hN0'
  have hdt : ∀ k, ((t (k + 1) : ℝ) - t k) = ((T / N : ℝ≥0) : ℝ) := by
    intro k
    simp only [t]
    push_cast
    ring
  have hhr : (0 : ℝ) < ((T / N : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr hh
  have hmono : ∀ k, t k ≤ t (k + 1) := by
    intro k
    rw [← NNReal.coe_le_coe]
    linarith [hdt k]
  have one_le : ∀ k, k + 1 ≤ N →
      1 ≤ ∫⁻ ω, (∫⁻ x in Set.Ioc (t k : ℝ) (t (k + 1)), ‖G ω x‖ₑ ^ 2) ∂P := by
    intro k hk
    have h := step (t k) (t (k + 1)) (hmono k) (ht_le (k + 1) hk)
    rw [hdt k] at h
    have h0 : ENNReal.ofReal ((T / N : ℝ≥0) : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hhr).ne'
    rw [← ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top, mul_one]
    exact h
  have hsum : ∀ m, m ≤ N →
      (m : ℝ≥0∞) ≤ ∫⁻ ω, (∫⁻ x in Set.Ioc (0 : ℝ) (t m), ‖G ω x‖ₑ ^ 2) ∂P := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := one_le m hm
      calc ((m + 1 : ℕ) : ℝ≥0∞) = (m : ℝ≥0∞) + 1 := by push_cast; ring
        _ ≤ ∫⁻ ω, (∫⁻ x in Set.Ioc (0 : ℝ) (t m), ‖G ω x‖ₑ ^ 2) ∂P +
            ∫⁻ ω, (∫⁻ x in Set.Ioc (t m : ℝ) (t (m + 1)), ‖G ω x‖ₑ ^ 2) ∂P := add_le_add h1 h2
        _ ≤ ∫⁻ ω, ((∫⁻ x in Set.Ioc (0 : ℝ) (t m), ‖G ω x‖ₑ ^ 2) +
            ∫⁻ x in Set.Ioc (t m : ℝ) (t (m + 1)), ‖G ω x‖ₑ ^ 2) ∂P := le_lintegral_add _ _
        _ = ∫⁻ ω, (∫⁻ x in Set.Ioc (0 : ℝ) (t (m + 1)), ‖G ω x‖ₑ ^ 2) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [← lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
            Set.Ioc_union_Ioc_eq_Ioc (t m).coe_nonneg (NNReal.coe_le_coe.mpr (hmono m))]
  have hfinal : (N : ℝ≥0∞) ≤ ∫⁻ ω, ‖G ω‖ₑ ^ 2 ∂P := by
    calc (N : ℝ≥0∞) ≤ ∫⁻ ω, (∫⁻ x in Set.Ioc (0 : ℝ) (t N), ‖G ω x‖ₑ ^ 2) ∂P := hsum N le_rfl
      _ ≤ ∫⁻ ω, (∫⁻ x in Set.Ioc (0 : ℝ) T, ‖G ω x‖ₑ ^ 2) ∂P :=
          lintegral_mono fun ω => lintegral_mono_set
            (Set.Ioc_subset_Ioc le_rfl (NNReal.coe_le_coe.mpr (ht_le N le_rfl)))
      _ = ∫⁻ ω, ‖G ω‖ₑ ^ 2 ∂P := lintegral_congr fun ω => (hnorm ω).symm
  have := ENNReal.toReal_mono hfin.ne hfinal
  rw [ENNReal.toReal_natCast] at this
  linarith
