import OMAStatements.S_mo_76857
import Mathlib

/-!
Chebyshev's inequality for the empirical mean of `N` i.i.d. `{0,1}`-valued variables:
the coordinates of the product measure are independent, each has variance at most `1/4`,
so the sum has variance at most `N/4` and mean `N * m`.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_76857.main := by
  intro V _ G x y p hp N hN ε hε
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = OMA.S_mo_76857.deletionLaw p hp := ⟨_, rfl⟩
  have hμprob : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  rw [← hμ]
  obtain ⟨P, hP⟩ : ∃ P : Measure (Fin N → Sym2 V → Bool), P = Measure.pi (fun _ : Fin N => μ) :=
    ⟨_, rfl⟩
  have hPprob : IsProbabilityMeasure P := by rw [hP]; infer_instance
  rw [← hP]
  let Y : (Sym2 V → Bool) → ℝ := fun a => OMA.S_mo_76857.hit (OMA.S_mo_76857.retained G a) x y
  let Z : Fin N → (Fin N → Sym2 V → Bool) → ℝ := fun i ω => Y (ω i)
  let S : (Fin N → Sym2 V → Bool) → ℝ := fun ω => ∑ i, Y (ω i)
  show P {ω | ε ≤ |S ω / (N : ℝ) - ∫ a, Y a ∂μ|} ≤ ENNReal.ofReal (1 / (4 * (N : ℝ) * ε ^ 2))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hY01 : ∀ a, Y a ∈ Set.Icc (0 : ℝ) 1 := by
    intro a
    simp only [Y, OMA.S_mo_76857.hit]
    split_ifs <;> norm_num
  have hZ01 : ∀ i ω, Z i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ω => hY01 (ω i)
  have hZm : ∀ i, Measurable (Z i) := fun i => Measurable.of_discrete
  have hZL : ∀ i (q : ENNReal), MemLp (Z i) q P := fun i q =>
    MemLp.of_bound (hZm i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hZ01 i ω).1, (hZ01 i ω).2])
  have hZint : ∀ i, Integrable (Z i) P := fun i => memLp_one_iff_integrable.mp (hZL i 1)
  have hSdef : (∑ i, Z i) = S := by
    funext ω
    exact Finset.sum_apply ω Finset.univ Z
  have hSL : MemLp S 2 P :=
    MemLp.of_bound (Measurable.of_discrete : Measurable S).aestronglyMeasurable (N : ℝ)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => (hY01 (ω i)).1)]
        calc ∑ i, Y (ω i) ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hY01 (ω i)).2
          _ = N := by simp)
  have hind : iIndepFun Z P := by
    rw [hP]
    exact iIndepFun_pi (X := fun _ => Y) (fun _ => Measurable.of_discrete.aemeasurable)
  have hvar : variance (∑ i, Z i) P = ∑ i, variance (Z i) P :=
    IndepFun.variance_sum (fun i _ => hZL i 2) (fun i _ j _ hij => hind.indepFun hij)
  have hvarle : ∀ i, variance (Z i) P ≤ 1 / 4 := fun i =>
    (variance_le_sq_of_bounded (Filter.Eventually.of_forall (hZ01 i))
      (hZm i).aemeasurable).trans (by norm_num)
  have hvarS : variance S P ≤ N / 4 := by
    rw [← hSdef, hvar]
    calc ∑ i, variance (Z i) P ≤ ∑ _i : Fin N, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => hvarle i
      _ = N / 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hev : ∀ i, ∫ ω, Z i ω ∂P = ∫ a, Y a ∂μ := by
    intro i
    have h := integral_map (μ := P) (φ := Function.eval i) (f := Y)
      (measurable_pi_apply i).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    have hmap : Measure.map (Function.eval i) P = μ := by
      rw [hP]
      exact (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq
    rw [hmap] at h
    exact h.symm
  have hmean : ∫ ω, S ω ∂P = (N : ℝ) * ∫ a, Y a ∂μ := by
    show ∫ ω, ∑ i, Z i ω ∂P = (N : ℝ) * ∫ a, Y a ∂μ
    rw [integral_finsetSum _ (fun i _ => hZint i), Finset.sum_congr rfl (fun i _ => hev i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc P {ω | ε ≤ |S ω / (N : ℝ) - ∫ a, Y a ∂μ|}
      ≤ P {ω | ε * N ≤ |S ω - ∫ ω, S ω ∂P|} := by
        apply measure_mono
        intro ω hω
        have hω' : ε ≤ |S ω / (N : ℝ) - ∫ a, Y a ∂μ| := hω
        show ε * N ≤ |S ω - ∫ ω, S ω ∂P|
        have e : S ω - N * ∫ a, Y a ∂μ = N * (S ω / N - ∫ a, Y a ∂μ) := by
          linear_combination (-(S ω)) * (mul_inv_cancel₀ hNne)
        rw [hmean, e, abs_mul, abs_of_pos hNpos]
        nlinarith
    _ ≤ ENNReal.ofReal (variance S P / (ε * N) ^ 2) :=
        meas_ge_le_variance_div_sq hSL (by positivity)
    _ ≤ ENNReal.ofReal (1 / (4 * (N : ℝ) * ε ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h := mul_le_mul_of_nonneg_right hvarS (by positivity : (0 : ℝ) ≤ 4 * N * ε ^ 2)
        nlinarith
