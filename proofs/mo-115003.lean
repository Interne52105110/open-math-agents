import OMAStatements.S_mo_115003
import Mathlib

/-!
Doeblin argument. The hypotheses give the minorization `r * π s ≤ K x s`. Writing
`K x s = g x + r * π s` and using invariance of `π`, one gets `∫ g dπ = (1 - r) * π s`, and the
measure inequality `π ≤ μ + c • π` is turned into `π ≤ K ∘ₘ μ + (c * (1 - r)) • π`. By induction
`π s ≤ (K^n ν) s + (1 - r)^n * π s`, which gives one bound; the other follows by complements.
-/

open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_115003.main := by
  intro X _ base p q π ν _ _ K _ r _ _ hp hq hπ hinv hmin
  have hminor : ∀ (x : X) (s : Set X), MeasurableSet s → (r : ℝ≥0∞) * π s ≤ K x s := by
    intro x s hs
    have hpt : ∀ y, (r : ℝ≥0∞) * (p y : ℝ≥0∞) ≤ OMA.S_mo_115003.acceptedDensity p q x y := by
      intro y
      unfold OMA.S_mo_115003.acceptedDensity
      rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
      refine le_min (hq y) ?_
      rw [mul_div_assoc, mul_comm r (p y)]
      gcongr
      exact (le_div_iff₀ (hp x)).mpr (hq x)
    calc (r : ℝ≥0∞) * π s = r * ∫⁻ y in s, (p y : ℝ≥0∞) ∂base := by
          rw [hπ, withDensity_apply _ hs]
      _ = ∫⁻ y in s, r * (p y : ℝ≥0∞) ∂base :=
          (lintegral_const_mul' _ _ ENNReal.coe_ne_top).symm
      _ ≤ ∫⁻ y in s, OMA.S_mo_115003.acceptedDensity p q x y ∂base := lintegral_mono hpt
      _ = base.withDensity (OMA.S_mo_115003.acceptedDensity p q x) s :=
          (withDensity_apply _ hs).symm
      _ ≤ K x s := Measure.le_iff'.mp (hmin x) s
  have step : ∀ (μ : Measure X) (c : ℝ≥0∞), IsProbabilityMeasure μ →
      (∀ s, MeasurableSet s → π s ≤ μ s + c * π s) →
      ∀ s, MeasurableSet s → π s ≤ (K ∘ₘ μ) s + c * ((1 : ℝ≥0∞) - r) * π s := by
    intro μ c hμ ih s hs
    obtain ⟨g, hg⟩ : ∃ g : X → ℝ≥0∞, ∀ x, g x = K x s - r * π s := ⟨_, fun _ => rfl⟩
    have hKg : ∀ x, K x s = g x + r * π s := fun x => by
      rw [hg x]
      exact (tsub_add_cancel_of_le (hminor x s hs)).symm
    have hbind : ∀ m : Measure X, IsProbabilityMeasure m →
        (K ∘ₘ m) s = ∫⁻ x, g x ∂m + r * π s := by
      intro m _
      rw [Measure.bind_apply hs K.aemeasurable, lintegral_congr hKg,
        lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have hπinv : π s = ∫⁻ x, g x ∂π + r * π s := by
      rw [← hbind π inferInstance, hinv]
    have hG : ∫⁻ x, g x ∂π = ((1 : ℝ≥0∞) - r) * π s := by
      have h1 := ENNReal.eq_sub_of_add_eq
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top π s)) hπinv.symm
      rw [h1, ENNReal.sub_mul (fun _ _ => measure_ne_top π s), one_mul]
    have hle : π ≤ μ + c • π := Measure.le_iff.mpr fun t ht => by
      rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact ih t ht
    have hint : ∫⁻ x, g x ∂π ≤ ∫⁻ x, g x ∂μ + c * ∫⁻ x, g x ∂π := by
      calc ∫⁻ x, g x ∂π ≤ ∫⁻ x, g x ∂(μ + c • π) := lintegral_mono' hle le_rfl
        _ = ∫⁻ x, g x ∂μ + c * ∫⁻ x, g x ∂π := by
          rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    calc π s = ∫⁻ x, g x ∂π + r * π s := hπinv
      _ ≤ (∫⁻ x, g x ∂μ + c * ∫⁻ x, g x ∂π) + r * π s := by gcongr
      _ = (K ∘ₘ μ) s + c * ((1 : ℝ≥0∞) - r) * π s := by
        rw [hbind μ hμ, hG]
        ring
  have key : ∀ n : ℕ, IsProbabilityMeasure ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) ∧
      ∀ s, MeasurableSet s →
        π s ≤ ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) s + ((1 : ℝ≥0∞) - r) ^ n * π s := by
    intro n
    induction n with
    | zero =>
      exact ⟨‹IsProbabilityMeasure ν›, fun s _ => by
        rw [pow_zero, one_mul]
        exact le_add_self⟩
    | succ n ih =>
      obtain ⟨hprob, ih⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨?_, fun s hs => ?_⟩
      · show IsProbabilityMeasure (K ∘ₘ ((fun μ : Measure X => K ∘ₘ μ)^[n] ν))
        infer_instance
      · rw [pow_succ]
        exact step _ _ hprob ih s hs
  intro n s hs
  obtain ⟨hprob, hk⟩ := key n
  have hb : ∀ t, MeasurableSet t →
      π t ≤ ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) t + ((1 : ℝ≥0∞) - r) ^ n := by
    intro t ht
    refine (hk t ht).trans ?_
    gcongr
    exact mul_le_of_le_one_right' prob_le_one
  show ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) s ≤ π s + ((1 : ℝ≥0∞) - r) ^ n ∧
    π s ≤ ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) s + ((1 : ℝ≥0∞) - r) ^ n
  refine ⟨?_, hb s hs⟩
  have h1 := hb sᶜ hs.compl
  have e1 : ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) s
      + ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) sᶜ = 1 := prob_add_prob_compl hs
  have e2 : π s + π sᶜ = 1 := prob_add_prob_compl hs
  refine ENNReal.le_of_add_le_add_right (measure_ne_top π sᶜ) ?_
  calc ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) s + π sᶜ
      ≤ ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) s
        + (((fun μ : Measure X => K ∘ₘ μ)^[n] ν) sᶜ + ((1 : ℝ≥0∞) - r) ^ n) := by gcongr
    _ = π s + ((1 : ℝ≥0∞) - r) ^ n + π sᶜ := by
      rw [← add_assoc, e1, add_right_comm, e2]
