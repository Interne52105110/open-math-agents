import OMAStatements.S_mo_349136
import Mathlib

/-!
Take a base point x₀ and the kernel K x = (1 - δ) • dirac x + δ • dirac x₀. It is Markov, moves
mass farther than ε only through the δ-part, and (K ∘ₘ μ) A = (1 - δ) μ A + δ dirac x₀ A, so the
total variation contracts by the factor 1 - δ. Since K x = K ∘ₘ dirac x the Dobrushin bound
follows, and for δ = 0 the kernel is the identity.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_349136.main := by
  intro X _ _ _ _ _ ε δ hε hδ0 hδ1
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ : ∃ p, p = ENNReal.ofReal (1 - δ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ENNReal.ofReal δ := ⟨_, rfl⟩
  have hpq : p + q = 1 := by
    rw [hp, hq, ← ENNReal.ofReal_add (by linarith) hδ0, sub_add_cancel, ENNReal.ofReal_one]
  have hmeas : Measurable (fun x : X => p • Measure.dirac x + q • Measure.dirac x₀) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact ((measurable_one.indicator hs).const_mul p).add measurable_const
  obtain ⟨K, hK⟩ : ∃ K : Kernel X X, ∀ x, K x = p • Measure.dirac x + q • Measure.dirac x₀ :=
    ⟨⟨_, hmeas⟩, fun _ => rfl⟩
  have hK' : ∀ x (s : Set X), MeasurableSet s →
      K x s = p * s.indicator 1 x + q * Measure.dirac x₀ s := by
    intro x s hs
    rw [hK, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' x hs]
  have hMarkov : IsMarkovKernel K := ⟨fun x => ⟨by
    rw [hK, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, mul_one, hpq]⟩⟩
  have hcomp : ∀ (m : Measure X) [IsProbabilityMeasure m] (A : Set X), MeasurableSet A →
      (K ∘ₘ m) A = p * m A + q * Measure.dirac x₀ A := by
    intro m _ A hA
    rw [Measure.bind_apply hA K.measurable.aemeasurable]
    have e : ∀ x, K x A = p * A.indicator 1 x + q * Measure.dirac x₀ A := fun x => hK' x A hA
    simp_rw [e]
    rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA,
      lintegral_const, measure_univ, mul_one]
  have hreal : ∀ (m : Measure X) [IsProbabilityMeasure m] (A : Set X), MeasurableSet A →
      (K ∘ₘ m).real A = (1 - δ) * m.real A + δ * (Measure.dirac x₀).real A := by
    intro m _ A hA
    simp only [measureReal_def]
    rw [hcomp m A hA, ENNReal.toReal_add
      (ENNReal.mul_ne_top (by rw [hp]; exact ENNReal.ofReal_ne_top) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (by rw [hq]; exact ENNReal.ofReal_ne_top) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hp, hq, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal hδ0]
  have habs : ∀ (m n : Measure X) [IsProbabilityMeasure m] [IsProbabilityMeasure n] (s : Set X),
      |m.real s - n.real s| ≤ 1 := by
    intro m n _ _ s
    have h1 : m.real s ≤ 1 := measureReal_le_one
    have h2 : n.real s ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ m.real s := measureReal_nonneg
    have h4 : 0 ≤ n.real s := measureReal_nonneg
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hne : Nonempty {s : Set X // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  have hle1 : ∀ (m n : Measure X) [IsProbabilityMeasure m] [IsProbabilityMeasure n],
      OMA.S_mo_349136.tv m n ≤ 1 := by
    intro m n _ _
    exact ciSup_le fun A => habs m n A
  have hbound : ∀ (m n : Measure X) [IsProbabilityMeasure m] [IsProbabilityMeasure n],
      OMA.S_mo_349136.tv (K ∘ₘ m) (K ∘ₘ n) ≤ (1 - δ) * OMA.S_mo_349136.tv m n := by
    intro m n _ _
    have hbdd : BddAbove (Set.range fun A : {s : Set X // MeasurableSet s} =>
        |m.real A - n.real A|) := ⟨1, by rintro _ ⟨A, rfl⟩; exact habs m n A⟩
    apply ciSup_le
    intro A
    rw [hreal m A A.2, hreal n A A.2]
    have e : (1 - δ) * m.real A + δ * (Measure.dirac x₀).real A
        - ((1 - δ) * n.real A + δ * (Measure.dirac x₀).real A)
        = (1 - δ) * (m.real A - n.real A) := by ring
    rw [e, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - δ)]
    exact mul_le_mul_of_nonneg_left (le_ciSup hbdd A) (by linarith)
  refine ⟨K, hMarkov, ?_, fun μ ν _ _ => hbound μ ν, ?_, ?_⟩
  · intro x
    have hS : MeasurableSet {y | ε < dist y x} :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
    have hx : x ∉ {y | ε < dist y x} := fun h : ε < dist x x => by
      rw [dist_self] at h
      linarith
    rw [hK' x _ hS, Set.indicator_of_notMem hx, mul_zero, zero_add, ← hq]
    calc q * Measure.dirac x₀ {y | ε < dist y x} ≤ q * 1 := by gcongr; exact prob_le_one
      _ = q := mul_one q
  · intro x y
    rw [← Measure.dirac_bind K.measurable x, ← Measure.dirac_bind K.measurable y]
    exact (hbound _ _).trans (mul_le_of_le_one_right (by linarith) (hle1 _ _))
  · intro hδ
    have hp1 : p = 1 := by rw [hp, hδ, sub_zero, ENNReal.ofReal_one]
    have hq0 : q = 0 := by rw [hq, hδ, ENNReal.ofReal_zero]
    refine ⟨id, measurable_id, Kernel.ext fun x => ?_, fun x => ?_⟩
    · rw [hK, hp1, hq0, one_smul, zero_smul, add_zero]
      exact (Kernel.deterministic_apply measurable_id x).symm
    · show dist x x ≤ ε
      rw [dist_self]
      exact hε.le
