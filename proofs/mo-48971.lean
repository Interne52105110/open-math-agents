import OMAStatements.S_mo_48971
import Mathlib

/-!
Total mass: `ofReal p + ofReal (1 - p) = ofReal 1 = 1`. Invariance: evaluate the bind on a
measurable set with `Measure.bind_apply`, split the integral over the two Dirac masses and use
`P a = δ_a`, `P b = δ_b`. Injectivity: evaluate both measures on `{a}` (where `δ_b` vanishes).
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_48971.main := by
  intro X _ _ P a b hab hP hPa hPb
  refine ⟨fun p hp hp1 => ⟨⟨?_⟩, ?_⟩, fun p q hp _ hq _ h => ?_⟩
  · rw [OMA.S_mo_48971.boundaryMix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add hp (by linarith), show p + (1 - p) = 1 by ring, ENNReal.ofReal_one]
  · ext s hs
    rw [Measure.bind_apply hs hP.aemeasurable]
    simp only [OMA.S_mo_48971.boundaryMix, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac, hPa, hPb, Measure.add_apply, Measure.smul_apply]
  · have hb : b ∉ ({a} : Set X) := fun h => hab (Set.mem_singleton_iff.mp h).symm
    have d1 : Measure.dirac a {a} = 1 := Measure.dirac_apply_of_mem (Set.mem_singleton a)
    have d2 : Measure.dirac b {a} = 0 := by
      rw [Measure.dirac_apply' b (measurableSet_singleton a), Set.indicator_of_notMem hb]
    have h1 := congrArg (fun μ : Measure X => μ {a}) h
    simp only [OMA.S_mo_48971.boundaryMix, Measure.add_apply, Measure.smul_apply, d1, d2,
      smul_eq_mul, mul_one, mul_zero, add_zero] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff hp hq).mp h1
