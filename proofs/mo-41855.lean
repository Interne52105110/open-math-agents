import OMAStatements.S_mo_41855
import Mathlib

/-!
Write `Z` for the normalizer and `ν = μ.withDensity (q / Z)`. Since `q > 0` a.e., for every
`μ`-integrable `g` the function `(q / Z) • (g / q)` agrees a.e. with `g / Z`, so `g / q` is
`ν`-integrable with `∫ g / q ∂ν = (∫ g ∂μ) / Z` (in particular `ν` is a probability measure).
All the remaining claims of the first part follow by algebra and limit arithmetic
(`1 / Z > 0` gives eventual positivity of the reference averages).
For the second part, `stationaryLaw μ 1 = (1 / μ(univ)) • μ`; testing with the constant `1`
gives `v = μ(univ)`, and testing with indicators identifies `π`.
-/

open OMA.S_mo_41855 MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_41855.main := by
  intro α _
  refine ⟨?_, ?_⟩
  · intro μ q hqm hqi hpos hZ
    have hZdef : ∫ x, q x ∂μ = normalizer μ q := rfl
    have hν : stationaryLaw μ q =
        μ.withDensity (fun x => (((q x / normalizer μ q).toNNReal : NNReal) : ENNReal)) := rfl
    have hmeas : Measurable fun x => (q x / normalizer μ q).toNNReal :=
      (hqm.div_const _).real_toNNReal
    have hgen : ∀ g : α → ℝ, Integrable g μ →
        Integrable (fun x => g x / q x) (stationaryLaw μ q) ∧
        ∫ x, g x / q x ∂(stationaryLaw μ q) = (∫ x, g x ∂μ) / normalizer μ q := by
      intro g hg
      have hae : (fun x => (q x / normalizer μ q).toNNReal • (g x / q x)) =ᵐ[μ]
          fun x => g x / normalizer μ q := by
        filter_upwards [hpos] with x hx
        rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (div_nonneg hx.le hZ.le)]
        linear_combination (g x / normalizer μ q) * mul_inv_cancel₀ hx.ne'
      constructor
      · rw [hν]
        exact (integrable_withDensity_iff_integrable_smul hmeas).2
          ((hg.div_const _).congr hae.symm)
      · rw [hν]
        refine (integral_withDensity_eq_integral_smul hmeas _).trans ?_
        refine (integral_congr_ae hae).trans ?_
        exact integral_div _ _
    have hprob : IsProbabilityMeasure (stationaryLaw μ q) := by
      constructor
      show μ.withDensity (fun x => ENNReal.ofReal (q x / normalizer μ q)) Set.univ = 1
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hqi.div_const _)
          (hpos.mono fun x hx => div_nonneg hx.le hZ.le),
        integral_div, hZdef, div_self hZ.ne', ENNReal.ofReal_one]
    refine ⟨hprob, fun f hf => ?_⟩
    obtain ⟨hfi, hfint⟩ := hgen f hf
    have heq : normalizer μ q * ((∫ x, f x ∂μ) / normalizer μ q) = ∫ x, f x ∂μ := by
      linear_combination (∫ x, f x ∂μ) * mul_inv_cancel₀ hZ.ne'
    refine ⟨hfi, hfint, ?_, hfi.const_mul _, ?_, fun sample hs => ⟨?_, fun r hr hr1 hsr => ?_⟩⟩
    · filter_upwards [hpos] with x hx
      linear_combination (-(f x * (q x * (q x)⁻¹))) * mul_inv_cancel₀ hZ.ne' -
        f x * mul_inv_cancel₀ hx.ne'
    · rw [integral_const_mul, hfint, heq]
    · have h := hs.const_mul (normalizer μ q)
      rw [hfint, heq] at h
      exact h
    · obtain ⟨_, hrint⟩ := hgen r hr
      rw [hrint, hr1] at hsr
      have hs' := hs
      rw [hfint] at hs'
      have hpos' : (0 : ℝ) < 1 / normalizer μ q := one_div_pos.2 hZ
      refine ⟨hsr.eventually_const_lt hpos', ?_⟩
      have h := hs'.div hsr hpos'.ne'
      have heq2 : (∫ x, f x ∂μ) / normalizer μ q / (1 / normalizer μ q) = ∫ x, f x ∂μ := by
        rw [div_div_eq_mul_div, div_one]
        linear_combination (∫ x, f x ∂μ) * inv_mul_cancel₀ hZ.ne'
      rw [heq2] at h
      exact h
  · intro μ _ hm π _ v
    have hnorm : normalizer μ (fun _ => 1) = μ.real Set.univ := by
      show ∫ _, (1 : ℝ) ∂μ = _
      rw [integral_const, smul_eq_mul, mul_one]
    have hlaw : stationaryLaw μ (fun _ => 1) = ENNReal.ofReal (1 / μ.real Set.univ) • μ := by
      show μ.withDensity (fun _ => ENNReal.ofReal (1 / normalizer μ (fun _ => 1))) = _
      rw [hnorm, withDensity_const]
    rw [hlaw]
    constructor
    · intro h
      have h1 : μ.real Set.univ * 1 = v * (π.real Set.univ * 1) := by
        have := h (fun _ => 1) (integrable_const 1)
        rwa [integral_const, integral_const] at this
      rw [probReal_univ (μ := π)] at h1
      have hv : v = μ.real Set.univ := by linarith
      subst hv
      refine ⟨rfl, ?_⟩
      ext A hA
      rw [Measure.smul_apply, smul_eq_mul]
      have h2 : μ.real A = μ.real Set.univ * π.real A := by
        have := h (A.indicator 1) ((integrable_const (1 : ℝ)).indicator hA)
        rwa [integral_indicator_one hA, integral_indicator_one hA] at this
      rw [← ENNReal.ofReal_toReal (measure_ne_top π A),
        ← ENNReal.ofReal_toReal (measure_ne_top μ A),
        ← ENNReal.ofReal_mul (one_div_pos.2 hm).le]
      congr 1
      rw [← measureReal_def, ← measureReal_def]
      linear_combination (-(1 / μ.real Set.univ)) * h2 -
        π.real A * inv_mul_cancel₀ hm.ne'
    · rintro ⟨rfl, rfl⟩ f _
      rw [integral_smul_measure, ENNReal.toReal_ofReal (one_div_pos.2 hm).le, smul_eq_mul]
      linear_combination (-(∫ x, f x ∂μ)) * mul_inv_cancel₀ hm.ne'
