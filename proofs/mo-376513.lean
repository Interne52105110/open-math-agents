import OMAStatements.S_mo_376513
import Mathlib

/-!
Part 1: a nonvanishing characteristic function is a continuous map into `ℂ \ {0}` with value `1 = exp 0`
at `0`; `exp` is a covering map onto `ℂ \ {0}` and `ℝ` is simply connected, so the lift through `exp`
normalized at `0` exists and is unique. Conversely `exp` never vanishes.
Part 2 is a tautology. Part 3: the law `(δ 1 + δ (-1)) / 2` has characteristic function `cos t`,
which vanishes at `π / 2`.
-/

open MeasureTheory Complex in
theorem OMA.solution : type_of% @OMA.S_mo_376513.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ _
    constructor
    · intro hne
      let f : C(ℝ, ℂ) := ⟨charFun μ, continuous_charFun⟩
      obtain ⟨F, ⟨hF0, hFf⟩, huniq⟩ :=
        isCoveringMapOn_exp.existsUnique_continuousMap_lifts f (a₀ := 0) (e₀ := 0)
          (by simp [f]) (fun a => hne a)
      exact ⟨F, ⟨hF0, hFf⟩, fun χ hχ => huniq χ hχ⟩
    · rintro ⟨ψ, ⟨_, hψ⟩, _⟩ t ht
      have h := congr_fun hψ t
      rw [Function.comp_apply, ht] at h
      exact exp_ne_zero _ h
  · intro μ _ ψ hψ0
    constructor
    · intro h
      exact ⟨ψ, ⟨⟨hψ0, h⟩, rfl⟩, fun χ hχ => hχ.2⟩
    · rintro ⟨χ, ⟨⟨_, hχ⟩, rfl⟩, _⟩
      exact hχ
  · let μ : Measure ℝ := (2⁻¹ : ENNReal) • (Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ))
    have hprob : IsProbabilityMeasure μ := by
      constructor
      rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
        one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    refine ⟨μ, hprob, Real.pi / 2, ?_⟩
    rw [charFun_apply_real, integral_smul_measure,
      integral_add_measure (integrable_dirac enorm_lt_top) (integrable_dirac enorm_lt_top),
      integral_dirac, integral_dirac]
    have e1 : ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * I = Real.pi / 2 * I := by
      push_cast
      ring
    have e2 : ((Real.pi / 2 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) * I = -Real.pi / 2 * I := by
      push_cast
      ring
    rw [e1, e2, exp_pi_div_two_mul_I, exp_neg_pi_div_two_mul_I, add_neg_cancel, smul_zero]
