import OMAStatements.S_mo_224818
import Mathlib

/-!
(→) Taking s = univ gives ∫ g(z.2) dρ = (1 - rate) ∫ g dμ, while the second marginal of ρ is μ
(swap invariance), so rate * ∫ g dμ = 0.
(←) ρ := ½ (law of (x, x)) + ½ (μ ⊗ μ) with rate ½: the diagonal part gives ∫_s g, the product
part gives (∫ 1_s)(∫ g) = 0.
-/

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_224818.main := by
  intro n μ _ g _ hg hint
  unfold OMA.S_mo_224818.HasSteinPair
  constructor
  · rintro ⟨ρ, rate, h0, h1, hfst, hswap, hid⟩
    have hu := hid Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ, one_mul, Measure.restrict_univ] at hu
    have hsnd : ρ.map Prod.snd = μ := by
      calc ρ.map Prod.snd = (ρ.map Prod.swap).map Prod.fst := by
            rw [Measure.map_map measurable_fst measurable_swap]; rfl
        _ = μ := by rw [hswap, hfst]
    have hgg : (∫ z, g z.2 ∂ρ) = ∫ x, g x ∂μ := by
      rw [← integral_map measurable_snd.aemeasurable (by rw [hsnd]; exact hg.aestronglyMeasurable),
        hsnd]
    rw [hgg] at hu
    have : rate * ∫ x, g x ∂μ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  · intro hz
    let d : (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) := fun x => (x, x)
    have hd : Measurable d := measurable_id.prodMk measurable_id
    have hc : ((2⁻¹ : ℝ≥0∞)).toReal = 2⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hcne : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
    refine ⟨(2⁻¹ : ℝ≥0∞) • μ.map d + (2⁻¹ : ℝ≥0∞) • μ.prod μ, 2⁻¹, by norm_num, by norm_num,
      ?_, ?_, ?_⟩
    · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
        Measure.map_map measurable_fst hd, Measure.map_fst_prod, measure_univ, one_smul]
      have : Prod.fst ∘ d = id := rfl
      rw [this, Measure.map_id, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
    · rw [Measure.map_add _ _ measurable_swap, Measure.map_smul, Measure.map_smul,
        Measure.map_map measurable_swap hd, Measure.prod_swap]
      rfl
    · intro s hs
      have hF : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2) :=
        ((measurable_const.indicator hs).comp measurable_fst).mul (hg.comp measurable_snd)
      have hpt : ∀ x, s.indicator (fun _ => (1 : ℝ)) x * g x = s.indicator g x := by
        intro x
        by_cases hx : x ∈ s <;> simp [hx]
      have hcomp : (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2) ∘ d = s.indicator g := by
        funext x
        exact hpt x
      have hI1 : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2) (μ.map d) := by
        rw [integrable_map_measure hF.aestronglyMeasurable hd.aemeasurable, hcomp]
        exact hint.indicator hs
      have hI2 : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2) (μ.prod μ) :=
        ((integrable_const (1 : ℝ)).indicator hs).mul_prod hint
      rw [integral_add_measure (hI1.smul_measure hcne) (hI2.smul_measure hcne),
        integral_smul_measure, integral_smul_measure, integral_prod_mul, hz,
        integral_map hd.aemeasurable hF.aestronglyMeasurable]
      have : (∫ x, s.indicator (fun _ => (1 : ℝ)) (d x).1 * g (d x).2 ∂μ) = ∫ x in s, g x ∂μ := by
        rw [← integral_indicator hs]
        exact integral_congr_ae (ae_of_all _ hpt)
      rw [this, hc, smul_eq_mul, smul_eq_mul]
      ring
