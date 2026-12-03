import OMAStatements.S_arxiv_1904_10858
import Mathlib

/-!
Hölder's inequality twice. The inner integral is bounded by the maximal function of `f` at
`x - t` times `c₁`; then the outer integral is bounded, again by Hölder, by the maximal
function of the maximal function at `x` times `c₂`.
-/

open MeasureTheory OMA.S_arxiv_1904_10858 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10858.main := by
  intro E _ _ _ μ p q hpq f a b hf hM ha hb r₁ r₂ c₁ c₂ h₁ h₂ x
  have step1 : ∀ t : E, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) ≤
      maximal μ p f (x - t) * c₁ := by
    intro t
    have hm : Measurable (fun s => f (x - t - s)) :=
      hf.comp (measurable_const.sub measurable_id)
    have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (ballAverage μ r₁) hpq
      (f := fun s => f (x - t - s)) (g := a) hm.aemeasurable ha.aemeasurable
    refine le_trans H (mul_le_mul' ?_ h₁)
    exact le_iSup (fun r : Set.Ioi (0 : ℝ) =>
      (∫⁻ s, f (x - t - s) ^ p ∂ballAverage μ r) ^ (1 / p)) r₁
  have hmeas : Measurable (fun t => maximal μ p f (x - t) * b t) :=
    (hM.comp (measurable_const.sub measurable_id)).mul hb
  have step3 : (∫⁻ t, maximal μ p f (x - t) * b t ∂ballAverage μ r₂) ≤
      maximal μ p (maximal μ p f) x * c₂ := by
    have hm : Measurable (fun t => maximal μ p f (x - t)) :=
      hM.comp (measurable_const.sub measurable_id)
    have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (ballAverage μ r₂) hpq
      (f := fun t => maximal μ p f (x - t)) (g := b) hm.aemeasurable hb.aemeasurable
    refine le_trans H (mul_le_mul' ?_ h₂)
    exact le_iSup (fun r : Set.Ioi (0 : ℝ) =>
      (∫⁻ t, maximal μ p f (x - t) ^ p ∂ballAverage μ r) ^ (1 / p)) r₂
  calc (∫⁻ t, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) * b t ∂ballAverage μ r₂)
      ≤ ∫⁻ t, c₁ * (maximal μ p f (x - t) * b t) ∂ballAverage μ r₂ := by
        refine lintegral_mono fun t => ?_
        calc (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) * b t
            ≤ (maximal μ p f (x - t) * c₁) * b t := mul_le_mul_left (step1 t) _
          _ = c₁ * (maximal μ p f (x - t) * b t) := by ring
    _ = c₁ * ∫⁻ t, maximal μ p f (x - t) * b t ∂ballAverage μ r₂ :=
        lintegral_const_mul _ hmeas
    _ ≤ c₁ * (maximal μ p (maximal μ p f) x * c₂) := mul_le_mul_right step3 _
    _ = c₁ * c₂ * maximal μ p (maximal μ p f) x := by ring
